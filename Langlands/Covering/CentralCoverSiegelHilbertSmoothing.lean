import Langlands.Covering.CentralCoverWeightedSmoothingOperator
import Langlands.Global.AdelicLocalFinitenessSmoothing

/-! # Smoothing from the weighted Siegel Hilbert space on a finite central covering -/

noncomputable section

universe u v w w'

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints LeftCosetSpace
  WeightedSiegel RepresentationGrowth AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "X" => LeftCosetSpace σ.range
local notation "qE" => LeftCosetSpace.mk σ.range

/-- In a Siegel height region containing every rational representative and its
translates by a finite family of kernel supports, right convolution defines
continuous operators on the weighted Hilbert space. -/
def CoverSiegelHilbertSmoothingStatement : Prop :=
  have := ‹IsAffine P.X.left›
  have := ‹IsClosedImmersion p.hom.hom.left›
  ∀ (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (Δ : Type w) [Fintype Δ] (r : ℕ)
    (e : RealCharacterDual F P ≃L[ℝ] ((Δ → ℝ) × (Fin r → ℝ)))
    (θ : Δ → ℝ) (Ω : Set (FiniteAdelicGroupPoints F G)), IsCompact Ω →
  ∀ (M t : ℝ), 0 < M → 0 ≤ t →
  (∀ x : A, ∃ q : Γ, finite F G (q.val * x) ∈ Ω ∧
    (∀ α, θ α ≤ (e (hK.height (q.val * x))).1 α) ∧
    adelicHeight F G rho (q.val * x) ≤ M * adelicHeight F G rho x ^ t) →
  ∀ (I : Type w') [Finite I] (h : I → E → ℂ), (∀ i, IsCoverTestFunction π (h i)) →
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ (τ : Δ → ℝ), (∀ α, τ α + δ < θ α) →
  ∀ (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (W r' : ℝ), 0 < W → 0 ≤ r' →
  (∀ a : A, Real.exp (ell (hK.height a)) ≤ W * adelicHeight F G rho a ^ r') →
  let S := siegelHeightRegion e τ
  let B := CoverHilbertSpace hK hπ σ ell S
  ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (L : Subgroup E),
    (∀ i, IsLeftInvariantUnder L (h i)) →
    ∃ T : I → (B →L[ℂ] UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L),
      ∀ i (b : B) (f : X → ℂ), Measurable f →
        f =ᵐ[coverAutomorphicMeasure hK hπ σ ell S] b → ∀ x,
          UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (T i b) x =
            coverRightConvolution hπ (h i) (f ∘ qE) x

include hσ in
theorem coverSiegelHilbertSmoothing :
    CoverSiegelHilbertSmoothingStatement hK hπ (σ := σ) rho hsmooth hcalc := by
  classical
  intro hN hrho Δ _ r e θ Ω hΩ M t hM ht hY I _ h hh
  let Y : Set A := {y | finite F G y ∈ Ω ∧ ∀ α, θ α ≤ (e (hK.height y)).1 α}
  have hYcov (x : A) : ∃ q : Γ, q.val * x ∈ Y ∧
      adelicHeight F G rho (q.val * x) ≤ M * adelicHeight F G rho x ^ t := by
    obtain ⟨q, hqf, hqθ, hqH⟩ := hY x
    exact ⟨q, ⟨hqf, hqθ⟩, hqH⟩
  let C := π '' (⋃ i, tsupport (h i))
  have hC : IsCompact C :=
    (isCompact_iUnion fun i => (hh i).2.1).image hπ.isCoveringMap.continuous
  let φ (α : Δ) : RealCharacterDual F P →ₗ[ℝ] ℝ :=
    (LinearMap.proj α).comp ((LinearMap.fst ℝ (Δ → ℝ) (Fin r → ℝ)).comp e.toLinearEquiv.toLinearMap)
  have hφ (α : Δ) : Continuous (φ α) :=
    ((continuous_apply α).comp continuous_fst).comp e.continuous
  obtain ⟨δ, hδ, hshift⟩ := hK.iwasawaHeightCoordinateRightShift Finset.univ φ (fun α _ => hφ α) C hC
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ ell hell W r' hW hr' hweight S B
  let : MeasurableSpace (RealCharacterDual F P) := borel _
  let : BorelSpace (RealCharacterDual F P) := ⟨rfl⟩
  have hSo : IsOpen S := isOpen_siegelHeightRegion e.continuous τ
  have hYS : MapsTo hK.height Y S := fun y hy α => by linarith [hy.2 α, hτ α]
  have hcover (x : A) : ∃ q : Γ, hK.height (q.val * x) ∈ S := by
    obtain ⟨q, hq, -⟩ := hYcov x
    exact ⟨q, hYS hq⟩
  have hYa (i : I) (x : E) (hx : π x ∈ Y) (a : E) (ha : a ∈ tsupport (h i)) :
      hK.height (π (x * a)) ∈ S := by
    intro α
    have hb := hshift (π x) (π a) ⟨a, mem_iUnion.mpr ⟨i, ha⟩, rfl⟩ α (Finset.mem_univ α)
    change |(e (hK.height (π x * π a))).1 α - (e (hK.height (π x))).1 α| ≤ δ at hb
    change τ α < (e (hK.height (π (x * a)))).1 α
    rw [map_mul]
    linarith [(abs_le.mp hb).1, hx.2 α, hτ α]
  obtain ⟨R₀, hR₀, hsm⟩ := coverWeightedSmoothingOperator hK hπ hσ rho hsmooth hcalc
    hN hrho ell hell W r' hW hr' hweight Y M t hM ht hYcov
  refine ⟨R₀, hR₀, fun R hR L hL => ?_⟩
  obtain ⟨s, rep, hs, hrep, _, _, hbound⟩ := coverWeightedHilbertRealization hK hπ σ ell S
  have hnorm (b : B) : let J := coverChamberSquareIntegral hK hπ ell S (s b ∘ qE)
      J < ∞ ∧ Real.sqrt J.toReal ≤ 1 * ‖b‖ := by
    have hb := hbound S 1 zero_le_one (by simp) b
    simpa only [hrep, Real.sqrt_one] using hb
  choose T hT using fun i => hsm R hR Ω hΩ (fun y hy => hy.1) S hSo hYS (h i) (hh i)
    (hYa i) L (hL i) B s (fun b => (hs b).1) 1 zero_le_one hnorm
  refine ⟨T, fun i b f hf hfb x => ?_⟩
  rw [hT i b x]
  have hae := coverHaar_ae_eq_of_automorphic_ae_eq hK hπ hσ ell hell S hSo.measurableSet
    hcover (hs b).1 hf ((hs b).2.trans hfb.symm)
  rw [coverRightConvolution_eq_integral, coverRightConvolution_eq_integral]
  exact integral_congr_ae (hae.mono fun z hz => congrArg (fun c => c * h i (x⁻¹ * z)) hz)

end Langlands.Covering.CentralCover
