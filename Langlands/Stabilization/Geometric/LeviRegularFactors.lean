import Langlands.Stabilization.Geometric.RegularOrbitFactors
import Langlands.Stabilization.Geometric.LeviRegularRestriction
import Langlands.Stabilization.Geometric.LeviHeightRestriction

/-! Regular stable sums from one measured lift per local ordinary orbit. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests OrbitalLift RegularOrbit
attribute [local instance] Component.pointTopology partTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (δ : ζ.RegularStableClass V)

/-- Choose an index independently for each ordinary local orbit occurring in the sum. -/
structure FactorChoice where
  index : ∀ i, ↥(factors δ i) → (D.places.tests i).Index
  mem : ∀ i a, (⟨(D.argument i (index i a)).j, (D.argument i (index i a)).y⟩ :
    (M.localGroup i.val).toMultipleGroup.points) ∈ a.val

theorem choices (h : D.CoversRegular) : Nonempty (D.FactorChoice δ) := by
  have hex (i : V) (a : ↥(factors δ i)) : ∃ q, (⟨(D.argument i q).j, (D.argument i q).y⟩ :
      (M.localGroup i.val).toMultipleGroup.points) ∈ a.val := by
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp a.property
    obtain ⟨_,j,y,_,hy,_⟩ := c.property
    have hm : (⟨j,y.val⟩ : M.Points V) ∈ c.val := by
      rw [hy]
      exact ⟨1,1,by simp⟩
    obtain ⟨q,hq⟩ := h i (j i) (y.val i) (δ.regular c hc _ hm i).1
    refine ⟨q,?_⟩
    rw [← he]
    exact ⟨_,hm,hq.symm⟩
  choose q hq using hex
  exact ⟨q,hq⟩

namespace FactorChoice
variable {D δ} (A : D.FactorChoice δ) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    (N : B.RegularNormalization) (frame : HaarFrame.{u})

def indices (p : Box δ) : ∀ i, (D.places.tests i).Index := fun i => A.index i (p i)

theorem mem_orbit (c : ↥δ.orbits) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    (⟨D.components (A.indices (project δ c)), D.tuple (A.indices (project δ c))⟩ :
      M.Points V) ∈ c.val.val :=
  (mem_iff hV).mpr fun i => A.mem i (project δ c i)

include hV in
theorem admissible_indices (p : Box δ) :
    RegularOrbit.Admissible δ p ↔ D.tuple (A.indices p) ∈ W.domain V (D.components (A.indices p)) := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := (admissible_iff hV δ p).mp h
    have hm := A.mem_orbit c hV
    have hd := RegularOrbit.in_domain (c := c.val)
      (x := ⟨D.components (A.indices (project δ c)), D.tuple (A.indices (project δ c))⟩) hm
    exact hd
  · exact fun h => ⟨⟨D.components (A.indices p),D.tuple (A.indices p)⟩,h,fun i => A.mem i (p i)⟩

abbrev Allowed (δ : ζ.RegularStableClass V) := {p : Box δ // RegularOrbit.Admissible δ p}

def argument (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (p : Allowed δ) : D.HeightIndex :=
  ⟨A.indices p.val, (A.admissible_indices hV p.val).mp p.property⟩

theorem belongs (p : Allowed δ) :
    (⟨D.components (A.indices p.val), D.tuple (A.indices p.val)⟩ : M.Points V) ∈
      ((factorEquiv δ hV).symm p).val.val := by
  obtain ⟨c,rfl⟩ := (factorEquiv δ hV).surjective p
  rw [Equiv.symm_apply_apply]
  exact A.mem_orbit c hV

/-- The actual ratio for this combination of local measures. -/
def ratio (N : B.RegularNormalization) (p : Allowed δ) : ℂˣ :=
  D.productRatio (A.indices p.val) (A.argument T.arch p).property
    (N.hasIntegral δ ((factorEquiv δ T.arch).symm p)) (A.belongs T.arch p)

def stableSum (N : B.RegularNormalization) (frame : HaarFrame.{u}) :
    (D.heightTests T.arch frame).Q →ₗ[ℂ] ℂ :=
  ∑ p : Allowed δ, (A.ratio N p : ℂ)⁻¹ • (D.heightTests T.arch frame).eval (A.argument T.arch p)

theorem coordinate (p : Allowed δ) (f : LinearMap.range D.restrictHeight)
    (hf : f.val ∈ T.space) :
    (A.ratio N p : ℂ)⁻¹ * (D.heightTests T.arch frame).orbital (A.argument T.arch p) f =
      B.invariant (B.orbital ((factorEquiv δ T.arch).symm p).val) ⟨_,hf⟩ := by
  have h := (N.hasIntegral δ ((factorEquiv δ T.arch).symm p)).spec
    (y := D.lift _ (A.argument T.arch p).property) (A.belongs T.arch p)
    (productMeasure T.arch _ (D.measures _ (A.argument T.arch p).property))
  have he : (D.heightTests T.arch frame).orbital (A.argument T.arch p) f =
      (A.ratio N p : ℂ) * B.invariant (B.orbital ((factorEquiv δ T.arch).symm p).val) ⟨_,hf⟩ :=
    h.value_eq ⟨_,hf⟩
  rw [he, inv_mul_cancel_left₀ (Units.ne_zero _)]

theorem stableSum_apply (f : LinearMap.range D.restrictHeight) (hf : f.val ∈ T.space) :
    A.stableSum N frame ((D.heightTests T.arch frame).classOf f) =
      B.regularStableSum δ ⟨_,hf⟩ := by
  rw [stableSum, LinearMap.sum_apply, DistributionBasis.regularStableSum,
    LinearMap.sum_apply, ← Finset.sum_attach δ.orbits, Finset.attach_eq_univ]
  apply Fintype.sum_equiv (factorEquiv δ T.arch).symm
  intro p
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact A.coordinate N frame p f hf

end FactorChoice

variable {D} {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    (N : B.RegularNormalization) (C : ∀ δ, D.FactorChoice δ) (frame : HaarFrame.{u})

def factorSums : (D.heightTests T.arch frame).Q →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => (C δ).stableSum N frame

theorem factorSums_kernel (f : LinearMap.range D.restrictHeight) (hf : f.val ∈ T.space) :
    (⟨_,hf⟩ : T.space) ∈ B.stablyNull ↔
      (D.heightTests T.arch frame).classOf f ∈ LinearMap.ker (factorSums N C frame) := by
  rw [N.kernel, DistributionBasis.mem_regularStableKernel, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun δ => by
    rw [factorSums, LinearMap.pi_apply, (C δ).stableSum_apply N frame f hf, Pi.zero_apply]

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
