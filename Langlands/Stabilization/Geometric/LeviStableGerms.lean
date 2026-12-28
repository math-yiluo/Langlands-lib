import Langlands.Stabilization.Geometric.LeviRecombinedRows
import Langlands.Stabilization.Geometric.LeviGermRestriction

/-! Products of local geometric functionals on the stable height quotient. -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u w t
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)
    (r : ∀ i, (D.places.tests i).Index → ℂˣ)
    (L : V → Filter (ζ.RegularStableClass V))

/-- One point at the given height in each varying local projection suffices. -/
theorem eventually_meetsHeight (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (i : M.Index) (base : W.domain V (M.indices V i))
    (hs : ∀ v, ∀ᶠ δ in L v, ∃ q ∈ (localSum h r v δ).support, D.AtLevel i base v q) :
    ∀ᶠ y in Filter.pi L, MeetsHeight y := by
  refine (eventually_pi hs).mono fun y hy => ?_
  choose q hq ht using hy
  refine ⟨⟨D.components q,D.tuple q⟩,D.domain_of_level hV i base q ht,?_⟩
  intro v
  obtain ⟨b,hb⟩ := ((localChoices h (y v)).mem_support hV
    (localRatios h r (y v)) v _).mp (hq v)
  change Occurs (y v) v ⟨(D.argument v (q v)).j,(D.argument v (q v)).y⟩
  rw [← hb]
  exact (localChoices h (y v)).represents v b

variable [Subsingleton M.Index] {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (a : ζ.RegularStableClass V → ℂˣ)

/-- Pull back stable sums along recombination, using zero outside its domain. -/
def stableTable : stableTarget B →ₗ[ℂ] ((V → ζ.RegularStableClass V) → ℂ) :=
  LinearMap.pi fun y => if hy : MeetsHeight y then
    (LinearMap.proj (recombine y hV hy)).comp (scaledRead N a) else 0

theorem stableTable_apply (x : stableTarget B) {y : V → ζ.RegularStableClass V}
    (hy : MeetsHeight y) :
    stableTable N a x y = scaledRead N a x (recombine y hV hy) := by
  rw [stableTable, LinearMap.pi_apply, dite_eq_left hy]
  rfl

variable (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    (hr : ∀ δ (p : FactorChoice.Allowed δ),
      (localChoices h δ).ratio N p = a δ * ∏ i, localRatios h r δ i (p.val i))
    (hl : ∀ᶠ y in Filter.pi L, MeetsHeight y)

include hr hl in
theorem stableTable_germ (f : D.places.functions l s) :
    toGerm (Filter.pi L) (stableTable N a (D.stableSpan l s hV hp c B f)) =
      toGerm (Filter.pi L)
        (D.rowValues (I := fun _ => ζ.RegularStableClass V) (localSum h r) l s f) := by
  apply Germ.coe_eq.mpr
  exact hl.mono fun y hy => (stableTable_apply N a _ hy).trans
    (recombined_read h r hV y l s hp c N a hr hy f).symm

abbrev sumTests (h : D.CoversRegular) (r : ∀ i, (D.places.tests i).Index → ℂˣ) (i : V) :=
  projectedTests (localChoices h) (localRatios h r) i

variable {Γ : V → Type t} (P : ∀ i, (sumTests h r i).Q →ₗ[ℂ] (Γ i → ℂ))
    (j : ∀ i, Γ i)
    (hg : ∀ i, (LinearMap.proj (j i)).comp (P i) ∈ geometricAt (sumTests h r i) (L i))

/-- The product germ acts on stable classes by their regular stable sums. -/
def stableProductGerm : stableTarget B →ₗ[ℂ] ℂ :=
  (measured (sumTests h r) L P j hg).comp
    ((toGerm (Filter.pi L)).comp (stableTable N a))

theorem stableProductGerm_congr {x y : stableTarget B}
    (he : ∀ᶠ z in Filter.pi L, ∀ hz : MeetsHeight z,
      stableRead N x (recombine z hV hz) = stableRead N y (recombine z hV hz)) :
    stableProductGerm h r L N a P j hg x = stableProductGerm h r L N a P j hg y := by
  apply congrArg (measured (sumTests h r) L P j hg)
  apply Germ.coe_eq.mpr
  refine he.mono fun z hz => ?_
  change stableTable N a x z = stableTable N a y z
  by_cases hu : MeetsHeight z
  · rw [stableTable_apply N a x hu,stableTable_apply N a y hu]
    exact congrArg ((a (recombine z hV hu) : ℂ) * ·) (hz hu)
  · simp only [stableTable,LinearMap.pi_apply,dite_eq_right hu,LinearMap.zero_apply]

include hr hl in
theorem stableProductGerm_apply (f : D.places.functions l s) :
    stableProductGerm h r L N a P j hg (D.stableSpan l s hV hp c B f) =
      distributionProduct (sumTests h r) P
        (D.rowValues (I := fun _ => ζ.RegularStableClass V) (localSum h r) l s f) j := by
  rw [stableProductGerm,LinearMap.comp_apply,LinearMap.comp_apply,
    stableTable_germ h r L N a l s hp c hr hl f]
  exact LeviEpsilon.measured_regular (sumTests h r) L P j hg D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary f

include hr hl in
theorem stableProductGerm_output {X : Type*} [AddCommGroup X] [Module ℂ X]
    (E : X →ₗ[ℂ] stableTarget B) (Y : X →ₗ[ℂ] ((V → ζ.RegularStableClass V) → ℂ))
    (he : ∃ Q : X →ₗ[ℂ] D.places.functions l s,
      E = (D.stableSpan l s hV hp c B).comp Q ∧
      ∀ x, D.rowValues (I := fun _ => ζ.RegularStableClass V) (localSum h r) l s (Q x) = Y x)
    (x : X) :
    stableProductGerm h r L N a P j hg (E x) = distributionProduct (sumTests h r) P (Y x) j := by
  obtain ⟨Q,rfl,hQ⟩ := he
  rw [LinearMap.comp_apply,stableProductGerm_apply h r L N a l s hp c hr hl P j hg, hQ]

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
