import Langlands.Stabilization.Ordinary.Spectral.LevelElimination
import Langlands.Stabilization.Geometric.UnipotentStableTensors

/-! # Extension of regular stable rows by a fixed tensor factor -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain.Model

open DiscreteCoverage

universe w a b c
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  {L M : D.Level} (N : Model L)

/-- The geometric coefficient case associated to a distribution basis
at a discrete level, given its coefficient families. -/
def geometricCase (C : CoefficientFamilies.{0,a,b,c} N.basis) : CoefficientCase.{0,a,b,c} F :=
  ⟨G, D.Z, D.ζ, L.V, N.tests, N.basis, C⟩

variable {N} {C : CoefficientFamilies.{0,a,b,c} N.basis}
  (Y : (N.geometricCase C).Enlargement M.V) (hm : ∀ f, geometric M f ∈ Y.T.space)

/-- Use the tests and basis of the geometric enlargement at the new level. -/
def enlarged : Model M := ⟨Y.T, hm, Y.D⟩

variable {Y hm} {e : Refines L M} {g : Y.P.tests}

/-- The geometric tensor realizes enlargement of every discrete test. -/
def IsTensorExtension (e : Refines L M) (Y : (N.geometricCase C).Enlargement M.V)
    (g : Y.P.tests) : Prop :=
  ∀ f, geometric M (e.enlarge f) = (Y.P.tensor (N.realize f) g).val

namespace IsTensorExtension

variable (h : IsTensorExtension e Y g) (P : Y.RegularProducts)

include h in
private theorem fibre_mem (δ : (N.geometricCase C).ζ.RegularStableClass M.V) (k : ↥P.K) :
    (∑ d ∈ P.fibre δ k, (Y.D.invariant (Y.D.orbital (P.pair (d,k)))).comp
      ((enlarged Y hm).realize.comp e.enlarge)) ∈ Submodule.span ℂ (Set.range N.stableRow) := by
  rcases (P.fibre δ k).eq_empty_or_nonempty with hz | hn
  · rw [hz, Finset.sum_empty]
    exact Submodule.zero_mem _
  obtain ⟨t, ht⟩ := P.factor δ k g
  have he (f : L.Tests) : (enlarged Y hm).realize (e.enlarge f) = Y.P.tensor (N.realize f) g :=
    Subtype.ext (h f)
  suffices (∑ d ∈ P.fibre δ k, (Y.D.invariant (Y.D.orbital (P.pair (d,k)))).comp
      ((enlarged Y hm).realize.comp e.enlarge)) = t • N.stableRow (P.original δ k hn) by
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
    stableRow, DistributionBasis.regularStableSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  change Y.D.invariant (Y.D.orbital (P.pair (d,k))) ((enlarged Y hm).realize (e.enlarge f)) = _
  rw [he]
  exact (ht d hd (N.realize f)).trans (mul_comm _ _)

include h P in
/-- Regroup the finite orbit sum in fibres over the added orbital classes.
Every nonempty fibre contributes a scalar multiple of an old stable row. -/
theorem extendsRows (Q : Y.D.RegularNormalization) : N.ExtendsRows (enlarged Y hm) e := by
  intro (δ : (N.geometricCase C).ζ.RegularStableClass M.V)
  let b (d : (N.geometricCase C).ζ.OrbitalClass M.V) :=
    (Y.D.invariant (Y.D.orbital d)).comp ((enlarged Y hm).realize.comp e.enlarge)
  have off (d) (hd : d ∈ δ.orbits) (hn : d ∉ Set.range P.pair) : b d = 0 := by
    apply LinearMap.ext
    intro f
    have he : (enlarged Y hm).realize (e.enlarge f) = Y.P.tensor (N.realize f) g := Subtype.ext (h f)
    change Y.D.invariant (Y.D.orbital d) ((enlarged Y hm).realize (e.enlarge f)) = 0
    rw [he]
    exact P.off_range δ Q (N.realize f) g d hd hn
  have he : ((enlarged Y hm).stableRow δ).comp e.enlarge = ∑ d ∈ δ.orbits, b d := by
    apply LinearMap.ext
    intro f
    simp only [stableRow, DistributionBasis.regularStableSum, b, LinearMap.comp_apply,
      LinearMap.sum_apply]
    rfl
  rw [he, ← Finset.sum_preimage P.pair δ.orbits P.pair.injective.injOn b off]
  let s := δ.orbits.preimage P.pair P.pair.injective.injOn
  have hs : ∀ i ∈ s, i.2 ∈ s.image Prod.snd := fun _ hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  refine Submodule.sum_mem _ fun k _ => ?_
  convert h.fibre_mem (hm := hm) P δ k using 1
  refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
  · rintro ⟨d,k'⟩ hi
    obtain ⟨hd,rfl⟩ := Finset.mem_filter.mp hi
    exact (P.mem_fibre _ _ _).mpr (Finset.mem_preimage.mp hd)
  · intro i hi j hj hij
    exact Prod.ext hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  · intro d hd
    exact ⟨(d,k), Finset.mem_filter.mpr
      ⟨Finset.mem_preimage.mpr ((P.mem_fibre _ _ _).mp hd), rfl⟩, rfl⟩
  · intro i hi
    exact congrArg (fun j => b (P.pair j)) (show i = (i.1,k) from Prod.ext rfl (Finset.mem_filter.mp hi).2)

end IsTensorExtension
end Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain.Model
