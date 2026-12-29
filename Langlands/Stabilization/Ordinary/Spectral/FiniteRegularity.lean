import Langlands.Stabilization.Ordinary.Spectral.LevelRegularity
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Global.AdelicL2CommonLevel

/-! Uniform finite invariance of the projected two-sided kernels. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported Topology Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.RealReductive Langlands.HarmonicAnalysis
open Langlands.Analysis

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open CentralFibre CentralDatum.Level
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}

local notation "D" => FiniteAdelicGroupPoints F G

section
variable (m : L.Measures) (P : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))

/-- The rightmost convolution factor is the product of the original kernels. -/
theorem right_kernel (j : Factors.Index P) (x : L.Domain) :
    UnitaryOrbit.involution (pure m (Factors.outer P j)) x =
      ∏ v, (P v).kernel (j v) (x.val v) := by
  change star (∏ v, star ((P v).kernel (j v) ((x.val v)⁻¹)⁻¹)) = _
  simp only [inv_inv, star_prod, star_star]

omit [LocallyOfFiniteType G.X.hom] in
private theorem eventually_fix (j : Factors.Index P)
    (hf : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ L.V),
      IsLocallyConstant ((P ⟨_,hv⟩).kernel (j ⟨_,hv⟩) : PlaceGroupPoints F G (.inr v) → ℂ))
    (v : L.V) :
    ∀ᶠ k : D in 𝓝 1, ∀ x, (P v).kernel (j v) (x * atPlace F G v.val (ofFinite F G k)) =
      (P v).kernel (j v) x := by
  rcases v with ⟨w,hw⟩
  cases w with
  | inl w =>
    exact Eventually.of_forall fun k x => by rw [atPlace_inl_ofFinite, mul_one]
  | inr w =>
    let g := (P ⟨Sum.inr w,hw⟩).kernel (j ⟨_,hw⟩)
    have ho := isOpen_biStabilizer (hf w hw) g.hasCompactSupport
    have h : ∀ᶠ k : D in 𝓝 1, atPlace F G (.inr w) (ofFinite F G k) ∈ biStabilizer g :=
      (ho.preimage ((atPlace F G (.inr w)).continuous.comp (ofFinite F G).continuous)).mem_nhds
        (by
          change atPlace F G (.inr w) (ofFinite F G 1) ∈ biStabilizer g
          rw [map_one,map_one]
          exact Subgroup.one_mem _)
    exact h.mono fun k hk x => (mem_biStabilizer.mp hk x).2

/-- The finite neighbourhood depends only on the outer tuple. -/
theorem finite_regular (j : Factors.Index P)
    (hf : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ L.V),
      IsLocallyConstant ((P ⟨_,hv⟩).kernel (j ⟨_,hv⟩) : PlaceGroupPoints F G (.inr v) → ℂ)) :
    ∀ᶠ k : D in 𝓝 1, ∀ hk : atPlaces F G L.V (ofFinite F G k) ∈ localDomain L.V A.Z,
      ∀ (b : C_c(L.Domain, ℂ)) (x : L.Domain),
        let p := CentralLift.project m.dz L.character (outerProduct m (pure m (Factors.outer P j)) b)
        p (x * ⟨_,hk⟩) = p x := by
  have := m.lc
  filter_upwards [eventually_all.mpr (eventually_fix P j hf)] with k h
  intro hk b x p
  let t : L.Domain := ⟨_,hk⟩
  let f := pure m (Factors.outer P j)
  have hr (y : L.Domain) : UnitaryOrbit.involution f (y * t) = UnitaryOrbit.involution f y := by
    rw [right_kernel, right_kernel]
    exact Finset.prod_congr rfl fun v _ => h v (y.val v)
  have he (y : L.Domain) : outerProduct m f b (y * t) = outerProduct m f b y := by
    unfold outerProduct
    simp only [compactlySupportedMulConvolution_apply, ← mul_assoc, hr]
  change CentralLift.project m.dz L.character (outerProduct m f b) (x * t) = _
  simp only [CentralLift.project, ← mul_assoc, he, p, f]

end

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]
    (R : ∀ w, RealReductiveGroup (E w) (PlaceGroupPoints F G (.inl w)))
    (U : ∀ v : FinitePlace F, {K : OpenSubgroup (PlaceGroupPoints F G (.inr v)) //
      IsCompact (K : Set (PlaceGroupPoints F G (.inr v)))})

/-- The family using all Schwartz–Bruhat functions at finite places and
right compact-finite smooth tests at the infinite places of the level. -/
def mixed (L : A.Level) (v : L.V) : Factors (PlaceGroupPoints F G v.val) :=
  Factors.atPlace R U v.val

theorem mixed_finite (m : L.Measures) (j : Factors.Index (mixed R U L)) :
    ∀ᶠ k : D in 𝓝 1, ∀ hk : atPlaces F G L.V (ofFinite F G k) ∈ localDomain L.V A.Z,
      ∀ (b : C_c(L.Domain, ℂ)) (x : L.Domain),
        let p := CentralLift.project m.dz L.character
          (outerProduct m (pure m (Factors.outer (mixed R U L) j)) b)
        p (x * ⟨_,hk⟩) = p x := by
  apply finite_regular
  intro v hv
  let g : SchwartzBruhat (PlaceGroupPoints F G (.inr v)) := j ⟨_,hv⟩
  exact g.locallyConstant

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
