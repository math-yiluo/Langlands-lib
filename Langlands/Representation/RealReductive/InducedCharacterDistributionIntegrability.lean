import Langlands.Representation.RealReductive.InducedCharacterFiniteDimensionalDistribution
import Langlands.Representation.RealReductive.InducingCharacterLeviSlice

/-! # Absolute convergence of the induced character distribution integral -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported Langlands.RealReductive NNReal Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviSlice
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "B" => (L × N) × K
local notation "eK" => R.maximalCompactZeroGroupEquiv

/-- In the product Haar coordinates, evaluate the test function at the compact
conjugate of `z n` and multiply by the Levi weight and the normalization `exp (ρ(H z))`. -/
def leviSliceCharacterIntegrand (a : L → ℂ) (w : C_c(R.zeroGroup, ℂ)) (p : B) : ℂ :=
  w ((eK p.2 : R.zeroGroup)⁻¹ * (P.inducingSliceHomeomorph p.1 : R.zeroGroup) * eK p.2) *
    (Real.exp (P.rho (P.splitCoord (P.leviSliceToLevi p.1.1))) : ℂ) * a p.1.1

variable [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

private theorem integrable_leviSliceCharacterIntegrand (a : L → ℂ) (w : C_c(R.zeroGroup, ℂ))
    (μL : Measure L) (μN : Measure N) [SFinite μL] [SFinite μN]
    [IsFiniteMeasureOnCompacts μN] (ha : LocallyIntegrable a μL) :
    Integrable (P.leviSliceCharacterIntegrand a w) ((μL.prod μN).prod R.maximalCompactHaar) := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set R.zeroGroup)
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let e (k : K) : R.zeroGroup := eK k
  let q (x : L × N) : R.zeroGroup := P.inducingSliceHomeomorph x
  let b (p : B) : ℂ := w ((e p.2)⁻¹ * q p.1 * e p.2) *
    (Real.exp (P.rho (P.splitCoord (P.leviSliceToLevi p.1.1))) : ℂ)
  have he : Continuous e := continuous_subtype_val.comp (eK).continuous
  have hq : IsClosedEmbedding q :=
    P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal.comp
      P.inducingSliceHomeomorph.isClosedEmbedding
  have hρ := P.rho.continuous_of_finiteDimensional.comp
    (P.continuous_splitCoord.comp P.continuous_leviSliceToLevi)
  have hb : Continuous b :=
    (w.continuous.comp (((he.comp continuous_snd).inv.mul (hq.continuous.comp continuous_fst)).mul
      (he.comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp (hρ.comp (continuous_fst.comp continuous_fst)).rexp)
  have hK : IsCompact (range e) := isCompact_range he
  have hsupport : HasCompactSupport b := by
    apply HasCompactSupport.intro
      ((hq.isCompact_preimage ((hK.mul w.hasCompactSupport).mul hK)).prod isCompact_univ)
    rintro ⟨x, k⟩ hx
    have hw : w ((e k)⁻¹ * q x * e k) = 0 := by
      by_contra hn
      apply hx
      refine ⟨?_, mem_univ _⟩
      change q x ∈ range e * tsupport w * range e
      have hInv : e k⁻¹ = (e k)⁻¹ := by
        dsimp only [e]
        rw [map_inv, Subgroup.coe_inv]
      have heq : e k * ((e k)⁻¹ * q x * e k) * e k⁻¹ = q x := by
        rw [hInv]
        group
      rw [← heq]
      exact Set.mul_mem_mul (Set.mul_mem_mul ⟨k, rfl⟩ (subset_tsupport w hn)) ⟨k⁻¹, rfl⟩
    change w ((e k)⁻¹ * q x * e k) * _ = 0
    rw [hw, zero_mul]
  exact LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((ha.comp_fst_prod μN).comp_fst_prod R.maximalCompactHaar) hb hsupport

omit [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem leviConjugationCoordinateIntegrand_eq_comp (a : L → ℂ)
    (w : C_c(R.zeroGroup, ℂ)) :
    P.leviConjugationCoordinateIntegrand a w =
      P.leviSliceCharacterIntegrand a w ∘
        Prod.map (P.leviNilradicalLangMap ∘ Prod.map id (Inv.inv : N → N)) (id : K → K) := by
  funext p
  let z := p.1.1
  let n : R.zeroGroup := ⟨p.1.2, P.nilradicalSubgroup_le_zeroGroup p.1.2.property⟩
  let k := (eK p.2 : R.zeroGroup)
  have harg : P.leviConjugation (P.leviConjugationRepresentative p) =
      k⁻¹ * (P.inducingSliceHomeomorph
        (z, P.nilradicalLangMap (P.leviSliceToLevi z) p.1.2⁻¹) : R.zeroGroup) * k := by
    rw [leviConjugationRepresentative, leviConjugationParameter, P.leviConjugation_mk]
    apply Subtype.ext
    change ((n : G) * (k : G))⁻¹ * (z : G) * ((n : G) * (k : G)) =
      (k : G)⁻¹ *
        ((z : G) * (P.nilradicalLangMap (P.leviSliceToLevi z) p.1.2⁻¹ : G)) * (k : G)
    rw [P.coe_nilradicalLangMap, Subgroup.coe_inv, inv_inv]
    change _ = (k : G)⁻¹ * ((z : G) *
      ((z : G)⁻¹ * (n : G)⁻¹ * (z : G) * (n : G))) * (k : G)
    group
  simp only [leviConjugationCoordinateIntegrand, harg, comp_apply, leviSliceCharacterIntegrand, z, k]
  exact mul_right_comm _ _ _

/-- The Lang substitution and nilradical inversion carry the integrable product
coordinate function to the integrand for the Jacobian-weighted measure. -/
theorem integrable_leviConjugationCoordinateIntegrand (hR : R.IsConnectedRealPoints)
    (a : L → ℂ) (w : C_c(R.zeroGroup, ℂ))
    (μL : Measure L) (μN : Measure N) [IsHaarMeasure μL] [IsHaarMeasure μN]
    (ha : LocallyIntegrable a μL) :
    Integrable (P.leviConjugationCoordinateIntegrand a w)
        (((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar) ∧
      (∫ p, P.leviConjugationCoordinateIntegrand a w p
        ∂(((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar)) =
      ∫ p, P.leviSliceCharacterIntegrand a w p ∂((μL.prod μN).prod R.maximalCompactHaar) := by
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set R.zeroGroup)
  let : LocallyCompactSpace L := P.isClosed_leviSlice.locallyCompactSpace
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  let : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  let μJ := μL.withDensity P.leviNilradicalLangDensity
  let : SigmaFinite μJ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have h := ((P.measurePreserving_leviNilradicalLangMap hR μL μN).comp
    ((MeasurePreserving.id μJ).prod (measurePreserving_inv μN))).prod
      (MeasurePreserving.id R.maximalCompactHaar)
  have hi := P.integrable_leviSliceCharacterIntegrand a w μL μN ha
  rw [P.leviConjugationCoordinateIntegrand_eq_comp a w]
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  have hm := integral_map h.measurable.aemeasurable (f := P.leviSliceCharacterIntegrand a w)
    (h.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [h.map_eq] at hm
  exact hm.symm

omit [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem measurable_leviConjugationIntegrand_inducingCharacterLeviSlice
    (hR : R.IsConnectedRealPoints) (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (hconj : ∀ x y : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (y * x * y⁻¹) = P.inducingCharacterTerm Θδ ν x)
    (hc : ContinuousOn Θδ {m : P.zeroLevi.zeroGroup | P.zeroLevi.IsRegular (m : P.zeroLeviSubgroup)})
    (w : C_c(R.zeroGroup, ℂ)) :
    Measurable (P.leviConjugationIntegrand (P.inducingCharacterLeviSlice Θδ ν)
      (P.inducingCharacterLeviSlice_conj Θδ ν hconj) w) := by
  classical
  let a := P.inducingCharacterLeviSlice Θδ ν
  let ha := P.inducingCharacterLeviSlice_conj Θδ ν hconj
  let s := {z : L | R.IsRegular (z : G)}
  let a' := s.indicator a
  have ha' (l z : L) : a' (l * z * l⁻¹) = a' z := by
    have hz : l * z * l⁻¹ ∈ s ↔ z ∈ s :=
      R.isRegular_conjugate_iff (l : G) (z : G)
    change s.indicator a (l * z * l⁻¹) = s.indicator a z
    by_cases h : z ∈ s
    · rw [indicator_of_mem (hz.mpr h), indicator_of_mem h]
      exact ha l z
    · rw [indicator_of_notMem (fun hz' => h (hz.mp hz')), indicator_of_notMem h]
  have hc' : ContinuousOn a' s :=
    (P.continuousOn_inducingCharacterLeviSlice_of_isConnectedRealPoints Θδ ν hR hc).congr
      (fun z hz => indicator_of_mem hz a)
  have hm := P.measurable_leviConjugationIntegrand_of_continuousOn_regular a' ha' w hR
    hc' (fun z hz => indicator_of_notMem (show z ∉ s from hz) a) w.continuous.measurable
  have heq : P.leviConjugationIntegrand a ha w = P.leviConjugationIntegrand a' ha' w := by
    funext q
    obtain ⟨⟨x, y⟩, rfl⟩ := Quotient.exists_rep q
    let z := P.leviSliceRangeEquiv.symm y
    have hrep : ConjugationQuotient.mk P.leviSliceRange x y =
        ConjugationQuotient.mk P.leviSliceRange
          (R.zeroGroupUnitsEquiv (R.zeroGroupUnitsEquiv.symm x)) (P.leviSliceRangeEquiv z) := by
      simp [z]
    have hI := connectedRealPointsInnerType A G R hR
    change P.leviConjugationIntegrand a ha w (ConjugationQuotient.mk _ x y) =
      P.leviConjugationIntegrand a' ha' w (ConjugationQuotient.mk _ x y)
    rw [hrep, P.leviConjugationIntegrand_mk a ha w hI,
      P.leviConjugationIntegrand_mk a' ha' w hI]
    by_cases hz : z ∈ s
    · rw [show a' z = a z from indicator_of_mem hz a]
    rw [show a' z = 0 from indicator_of_notMem hz a]
    let l := P.leviSliceToLevi z
    by_cases hl : P.leviGroup.IsRegular l
    · have hD : R.weylDiscriminant (l : G) = 0 := not_ne_iff.mp hz
      have hd := P.sqrt_abs_weylDiscriminant_levi hR l
      rw [hD, abs_zero, Real.sqrt_zero] at hd
      have hden : P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l)) = 0 :=
        (mul_eq_zero.mp hd.symm).resolve_right (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hl))
      change _ / (↑(P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l))) : ℂ) = _
      simp [hden]
    · rw [show a z = 0 from P.inducingCharacterLeviSlice_of_not_regular Θδ ν hl]
  exact heq.symm ▸ hm

variable [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]

set_option maxHeartbeats 600000 in
/-- The induced class function is integrable against every compactly supported
continuous test. Its integral equals the compactly conjugated Levi-slice integral
with the scalar of the forward Haar formula. -/
theorem integrable_inducedCharacter_mul (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (ν : P.ComplexDual) (μ : Measure R.zeroGroup) [IsHaarMeasure μ]
    (μM : Measure P.zeroLevi.zeroGroup) [IsHaarMeasure μM]
    (μA : Measure P.splitPartSlice) [IsHaarMeasure μA]
    (μN : Measure N) [IsHaarMeasure μN]
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (c : ℝ≥0)
    (hμ : μ = c • (((P.leviSliceProductMeasure μM μA).prod μN).prod R.maximalCompactHaar).map
      P.inducingSliceCompactMul)
    (w : C_c(R.zeroGroup, ℂ)) :
    Integrable (fun g => w g * P.inducedCharacter Θδ ν g) μ ∧
      (∫ g, w g * P.inducedCharacter Θδ ν g ∂μ) =
        ((c : ℝ) : ℂ) * ∫ p, P.leviSliceCharacterIntegrand (P.inducingCharacterLeviSlice Θδ ν) w p
          ∂(((P.leviSliceProductMeasure μM μA).prod μN).prod R.maximalCompactHaar) := by
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set R.zeroGroup)
  let : LocallyCompactSpace L := P.isClosed_leviSlice.locallyCompactSpace
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology P.zeroLevi.zeroGroup := P.zeroLevi.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace P.zeroLevi.zeroGroup := P.zeroLevi.locallyCompactSpace_zeroGroup
  let := P.secondCountableTopology_splitPartSlice
  let := P.locallyCompactSpace_splitPartSlice
  let μL := P.leviSliceProductMeasure μM μA
  let : IsHaarMeasure μL := P.isHaarMeasure_leviSliceProductMeasure μM μA
  let a := P.inducingCharacterLeviSlice Θδ ν
  let hconj := inducingCharacterTermInvariance R hR P δ μM inferInstance χM Θδ hΘ ν
  let ha := P.inducingCharacterLeviSlice_conj Θδ ν hconj
  have hm := P.measurable_leviConjugationIntegrand_inducingCharacterLeviSlice hR Θδ ν
    hconj hΘ.1 w
  have hloc := P.locallyIntegrable_inducingCharacterLeviSlice Θδ ν μA
    (P.locallyIntegrable_zeroLeviCharacter Θδ hΘ)
  obtain ⟨hi, hint⟩ := P.integrable_leviConjugationCoordinateIntegrand hR a w μL μN hloc
  obtain ⟨hfi, hfi_int⟩ := P.integrable_leviConjugationFiberSum_of_measurable a ha w hR hm
    μ μL μN c hμ hi
  have heq : P.leviConjugationFiberSum a ha w =ᵐ[μ] fun g => w g * P.inducedCharacter Θδ ν g :=
    (R.ae_isStronglyRegular_zeroGroup hR μ).mono fun _ hg =>
      P.leviConjugationFiberSum_eq_inducedCharacter hR hg Θδ ν hconj a ha
        (fun z _ => P.inducingCharacterTerm_leviSlice Θδ ν z) w
  exact ⟨hfi.congr heq, (integral_congr_ae heq).symm.trans (hfi_int.trans (congrArg _ hint))⟩

end Langlands.RealReductive.ParabolicPair
