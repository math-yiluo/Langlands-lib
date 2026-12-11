import Langlands.Representation.RealReductive.InducedCharacterDistributionIntegrability
import Langlands.Representation.RealReductive.InducedCompactPictureLeviTest

/-! # The diagonal compact-picture integral in Levi coordinates -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.RealReductive.ParabolicPair

universe u v

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.zeroGroup
local notation "S" => P.splitPartSlice
local notation "L" => P.leviSlice
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "eK" => R.maximalCompactZeroGroupEquiv
local notation "eM" => P.zeroLeviZeroGroupEquiv

variable [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- Inverting the compact variable and integrating first in the split and nilradical
coordinates identifies the Levi-slice integral with the integral of the diagonal
compact-picture tests paired with the inducing character. -/
theorem integral_leviSliceCharacterIntegrand_eq_diagonal
    (hR : R.IsConnectedRealPoints) (Θ : M₀ → ℂ) (ν : P.ComplexDual)
    (w : C_c(R.zeroGroup, ℂ)) (μM : Measure M₀) (μA : Measure S) (μN : Measure N)
    [IsHaarMeasure μM] [IsHaarMeasure μA] [IsHaarMeasure μN]
    (hΘ : LocallyIntegrable Θ μM) :
    (∫ p, P.leviSliceCharacterIntegrand (P.inducingCharacterLeviSlice Θ ν) w p
      ∂(((P.leviSliceProductMeasure μM μA).prod μN).prod R.maximalCompactHaar)) =
    ∫ k, ∫ m, P.inducedLeviTest μA μN ν w k k (eM m) * Θ m ∂μM ∂R.maximalCompactHaar := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let := P.zeroLevi.secondCountableTopology_zeroGroup
  let := P.zeroLevi.locallyCompactSpace_zeroGroup
  let := P.secondCountableTopology_splitPartSlice
  let := P.locallyCompactSpace_splitPartSlice
  let : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set R.zeroGroup)
  let : LocallyCompactSpace L := P.isClosed_leviSlice.locallyCompactSpace
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let μL := P.leviSliceProductMeasure μM μA
  let : IsHaarMeasure μL := P.isHaarMeasure_leviSliceProductMeasure μM μA
  let dk := R.maximalCompactHaar
  let : dk.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dk
  let μAN := μA.prod μN
  let σ := dk.prod (μM.prod μAN)
  let τ := (μL.prod μN).prod dk
  let eL : M₀ × S ≃ₜ L :=
    ((eM).toHomeomorph.prodCongr (Homeomorph.refl S)).trans P.leviSliceCoordinates.toHomeomorph
  let j : M₀ × (S × N) ≃ₜ L × N :=
    (Homeomorph.prodAssoc M₀ S N).symm.trans (eL.prodCongr (Homeomorph.refl N))
  have heL : MeasurePreserving eL (μM.prod μA) μL :=
    P.measurePreserving_leviSliceCoordinates μM μA
  have hj : MeasurePreserving j (μM.prod μAN) (μL.prod μN) :=
    (heL.prod (MeasurePreserving.id μN)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μM μA μN))
  let e : K × (M₀ × (S × N)) ≃ᵐ (L × N) × K :=
    ((MeasurableEquiv.inv K).prodCongr j.toMeasurableEquiv).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e σ τ :=
    Measure.measurePreserving_swap.comp ((measurePreserving_inv dk).prod hj)
  let a := P.leviSliceCharacterIntegrand (P.inducingCharacterLeviSlice Θ ν) w
  let B (p : K × (M₀ × (S × N))) :=
    P.inducedLeviTestCoefficient ν w p.1 p.1 (eM p.2.1) p.2.2
  let F (p : K × (M₀ × (S × N))) := B p * Θ p.2.1
  have hB : Continuous B :=
    (P.continuous_inducedLeviTestCoefficient ν w).comp'
      (((continuous_fst.prodMk continuous_fst).prodMk
        ((eM).continuous.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  obtain ⟨U, V, hU, hV, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν w
  have hBs : HasCompactSupport B := by
    apply HasCompactSupport.intro
      (isCompact_univ.prod (((eM).toHomeomorph.isCompact_preimage.mpr hU).prod hV))
    rintro ⟨k, m, q⟩ hp
    change ¬ (k ∈ (univ : Set K) ∧ eM m ∈ U ∧ q ∈ V) at hp
    exact h0 k k (eM m) q (not_and_or.mp fun h => hp ⟨mem_univ _, h⟩)
  let pSwap := Homeomorph.prodComm K (M₀ × (S × N))
  have hSwap : σ.map pSwap = (μM.prod μAN).prod dk := Measure.measurePreserving_swap.map_eq
  have hLocal : LocallyIntegrable (fun p : K × (M₀ × (S × N)) => Θ p.2.1) σ :=
    (locallyIntegrable_map_homeomorph
      (f := fun p : (M₀ × (S × N)) × K => Θ p.1.1) (μ := σ) pSwap).mp
        (hSwap.symm ▸ ((hΘ.comp_fst_prod μAN).comp_fst_prod dk))
  have hF : Integrable F σ := by
    simpa only [F, smul_eq_mul] using hLocal.integrable_smul_left_of_hasCompactSupport hB hBs
  have hreg : ∀ᵐ p : (L × N) × K ∂τ, R.IsRegular (p.1.1 : G) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μL) (ν := μN)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μL.prod μN) (ν := dk))).ae
        (P.ae_isRegular_leviSlice hR μL)
  have hEq : a ∘ e =ᵐ[σ] F := by
    filter_upwards [he.quasiMeasurePreserving.ae hreg] with p hp
    rcases p with ⟨k, m, H, n⟩
    let z := P.leviSliceCoordinates (eM m, H)
    have hz : R.IsRegular (z : G) := hp
    have hH : P.splitCoord (P.leviSliceToLevi z) = H.val.toAdd := by
      rw [← P.leviSliceCoordinates_symm_snd, P.leviSliceCoordinates.symm_apply_apply]
    have hInv : (eK k⁻¹ : R.zeroGroup) = (eK k : R.zeroGroup)⁻¹ := by
      rw [map_inv, Subgroup.coe_inv]
    change w ((eK k⁻¹ : R.zeroGroup)⁻¹ * (P.inducingSliceHomeomorph (z, n) : R.zeroGroup) *
        eK k⁻¹) * (Real.exp (P.rho (P.splitCoord (P.leviSliceToLevi z))) : ℂ) *
        P.inducingCharacterLeviSlice Θ ν z =
      w ((eK k : R.zeroGroup) * (P.inducingSliceHomeomorph (z, n) : R.zeroGroup) *
        (eK k : R.zeroGroup)⁻¹) * Complex.exp (ν H.val.toAdd + (P.rho H.val.toAdd : ℂ)) * Θ m
    rw [hInv, inv_inv,
      P.inducingCharacterLeviSlice_of_regular Θ ν (P.leviGroup_isRegular_of_isRegular_leviSlice hR hz),
      P.leviSliceZeroLevi_coordinates, hH, Complex.exp_add, Complex.ofReal_exp]
    ring
  calc
    _ = ∫ p, (a ∘ e) p ∂σ := (he.integral_comp' a).symm
    _ = ∫ p, F p ∂σ := integral_congr_ae hEq
    _ = _ := by
      rw [integral_prod F hF]
      apply integral_congr_ae
      filter_upwards [hF.prod_right_ae] with k hk
      rw [integral_prod _ hk]
      apply integral_congr_ae
      filter_upwards with m
      change (∫ q, P.inducedLeviTestCoefficient ν w k k (eM m) q * Θ m ∂μAN) = _
      rw [P.inducedLeviTest_apply, integral_mul_const]

end Langlands.RealReductive.ParabolicPair
