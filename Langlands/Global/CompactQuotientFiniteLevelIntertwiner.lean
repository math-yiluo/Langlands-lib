import Langlands.Global.CompactQuotientFiniteLevelFixedL2
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.TraceFormula.QuotientRightRegular

/-! # Localizing a real intertwiner to a finite-level slice -/

noncomputable section

open Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
  [IsTopologicalGroup G] [IsTopologicalGroup A] (Γ : Subgroup (G × A))

set_option hygiene false in
local notation "X" => LeftCosetSpace Γ

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X)

/-- Every nonzero class restricts nontrivially to at least one slice at the given level. -/
theorem exists_finiteLevelL2Restrict_ne_zero (K : OpenSubgroup A) {f : Lp ℂ 2 μ} (hf : f ≠ 0) :
    ∃ b : A, finiteLevelL2Restrict Γ K b μ f ≠ 0 := by
  classical
  by_contra! h
  have hzero (b : A) : ∀ᵐ q ∂μ, q ∈ finiteLevelSlice Γ K b → f q = 0 := by
    have hs := (isClopen_finiteLevelSlice Γ K b).2.measurableSet
    refine (ae_restrict_iff' hs).mp ((ae_restrict_iff_subtype hs).mpr ?_)
    have he := coeFn_finiteLevelL2Restrict Γ K b μ f
    rw [h b] at he
    filter_upwards [he, Lp.coeFn_zero ℂ 2 (finiteLevelSliceMeasure Γ K b μ)] with q hq h0
    exact hq.symm.trans h0
  obtain ⟨B, hB⟩ := isCompact_univ.elim_finite_subcover (finiteLevelSlice Γ K)
    (fun b => (isClopen_finiteLevelSlice Γ K b).2) (fun q _ => mem_iUnion.mpr
      (exists_mem_finiteLevelSlice Γ K q))
  apply hf
  apply Lp.ext
  filter_upwards [B.eventually_all.mpr (fun b _ => hzero b), Lp.coeFn_zero ℂ 2 μ] with q hq h0
  obtain ⟨b, hb, hqb⟩ := mem_iUnion₂.mp (hB (mem_univ q))
  exact (hq b hb hqb).trans h0.symm

variable [T2Space X] [IsFiniteMeasure μ] [μ.Regular]
  (hμ : ∀ a : G × A, MeasurePreserving (rightTranslate Γ a) μ μ)

set_option hygiene false in
local notation "R" => quotientRightRegular Γ μ hμ

section Average

variable [SecondCountableTopology A]
  (hA : (𝓝 (1 : A)).HasBasis
    (fun K : OpenSubgroup A => IsCompact (K : Set A)) (fun K => (K : Set A)))

include hA in
omit [IsFiniteMeasure μ] in
/-- A sufficiently small compact open average is nonzero on a given nonzero vector. Its
values are level-fixed, and it commutes with the real factor. -/
theorem exists_finiteLevelAverage_ne_zero {f : Lp ℂ 2 μ} (hf : f ≠ 0) :
    ∃ K : OpenSubgroup A, IsCompact (K : Set A) ∧
      ∃ P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, P f ≠ 0 ∧
        (∀ k : K, ∀ v, R (1, (k : A)) (P v) = P v) ∧
        (∀ g : G, ∀ v, P (R (g, 1) v) = R (g, 1) (P v)) := by
  have hcont (v : Lp ℂ 2 μ) : Continuous (fun a : A => R (1, a) v) :=
    (continuous_quotientRightRegular_apply Γ μ hμ v).comp (continuous_const.prodMk continuous_id)
  let U : Set A := {a | ‖R (1, a) f - f‖ < ‖f‖ / 2}
  have hU : U ∈ 𝓝 (1 : A) := by
    apply (isOpen_lt ((hcont f).sub continuous_const).norm continuous_const).mem_nhds
    change ‖R (1, 1) f - f‖ < ‖f‖ / 2
    rw [show ((1, 1) : G × A) = 1 from rfl, map_one]
    simpa only [one_apply_eq_self, sub_self, norm_zero] using
      half_pos (norm_pos_iff.mpr hf)
  obtain ⟨K, hK, hKU⟩ := hA.mem_iff.mp hU
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set A)
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ι : K →* G × A := (1 : K →* G).prod K.toSubgroup.subtype
  let σ : K →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := (R).comp ι
  have hσnorm (k : K) (v : Lp ℂ 2 μ) : ‖σ k v‖ = ‖v‖ :=
    norm_quotientRightRegular_apply Γ μ hμ (1, (k : A)) v
  have hσcont (v : Lp ℂ 2 μ) : Continuous fun k : K => σ k v :=
    (hcont v).comp continuous_subtype_val
  let P := compactIsometricAverage K σ hσnorm hσcont
  refine ⟨K, hK, P, ?_, ?_, ?_⟩
  · have hbound : ‖P f - f‖ ≤ ‖f‖ / 2 := by
      let κ := compactProbabilityHaar K
      have hres : (∫ k : K, (σ k f - f) ∂κ) = P f - f := by
        rw [integral_sub (compactIsometricOrbit_integrable K σ hσnorm hσcont f)
          (integrable_const f), integral_const, probReal_univ, one_smul,
          compactIsometricAverage_apply]
        rfl
      rw [← hres]
      have h := norm_integral_le_of_norm_le_const (μ := κ)
        (ae_of_all κ (fun k : K => (show ‖σ k f - f‖ < ‖f‖ / 2 from hKU k.2).le))
      simpa only [probReal_univ, mul_one] using h
    intro h0
    rw [h0, zero_sub, norm_neg] at hbound
    exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hf))) hbound
  · exact fun k v => compactIsometricAverage_fixed K σ hσnorm hσcont k v
  · intro g v
    symm
    refine compactIsometricAverage_intertwiner K σ hσnorm hσcont σ hσnorm hσcont
      (R (g, 1)) (fun k z => ?_) v
    change R (g, 1) (R (1, (k : A)) z) = R (1, (k : A)) (R (g, 1) z)
    simp only [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]

end Average

section Slice

variable (K : OpenSubgroup A) (b : A)

set_option hygiene false in
local notation "S" => finiteLevelSlice Γ K b
set_option hygiene false in
local notation "Y" => LeftCosetSpace (finiteLevelRealSubgroup Γ K b)
set_option hygiene false in
local notation "μS" => finiteLevelSliceMeasure Γ K b μ
set_option hygiene false in
local notation "ν" => finiteLevelRealMeasure Γ K b μ

/-- The isometric pullback from the real quotient into the slice `L²` space. -/
def finiteLevelSliceL2Pullback [MeasurableSpace Y] [BorelSpace Y] :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μS :=
  Lp.compMeasurePreservingₗᵢ ℂ (finiteLevelProjection Γ K b)
    (finiteLevelProjection_measurePreserving Γ K b μ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (ρ : G →* (V →L[ℂ] V))

private theorem restrict_intertwiner
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (κ : Measure K) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant]
    [MeasurableSpace Y] [BorelSpace Y]
    (J : V →L[ℂ] Lp ℂ 2 μ) (hJ : ∀ g v, J (ρ g v) = R (g, 1) (J v))
    (hfix : ∀ (k : K) v, R (1, (k : A)) (J v) = J v)
    (v : V) (hv : finiteLevelL2Restrict Γ K b μ (J v) ≠ 0) :
    ∃ F : V →L[ℂ] Lp ℂ 2 ν, F ≠ 0 ∧
      ∀ g x, F (ρ g x) = Lp.compMeasurePreserving _
        (finiteLevelRealMeasure_rightTranslate Γ K b μ (g, 1) (hμ (g, 1))) (F x) := by
  let U := finiteLevelSliceL2Pullback Γ μ K b
  let B := (finiteLevelL2Restrict Γ K b μ).comp J
  have hB (x : V) : B x ∈ LinearMap.range U.toLinearMap := by
    let hKS (k : K) :=
      finiteLevelTranslate_measurePreserving Γ K b μ (1, k) (hμ (1, (k : A)))
    have hfx (k : K) : Lp.compMeasurePreserving _ (hKS k) (B x) = B x := by
      change Lp.compMeasurePreserving _ (hKS k) (finiteLevelL2Restrict Γ K b μ (J x)) = _
      rw [← finiteLevelL2Restrict_translate Γ K b μ (1, k) (hμ (1, (k : A)))]
      exact congrArg (finiteLevelL2Restrict Γ K b μ) (hfix k x)
    exact mem_range_finiteLevelSlicePullback_of_fixed Γ K b μ κ (B x) hKS hfx
  let F := U.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.codRestrict _ hB)
  have hF (x : V) : U (F x) = B x :=
    congrArg Subtype.val (U.equivRange.apply_symm_apply ((B.codRestrict _ hB) x))
  refine ⟨F, ?_, fun g x => ?_⟩
  · intro hf
    apply hv
    change B v = 0
    rw [← hF, hf, zero_apply, map_zero]
  · let E := finiteLevelL2Extend Γ K b μ
    apply (E.comp U).injective
    change E (U (F (ρ g x))) = E (U (Lp.compMeasurePreserving _
      (finiteLevelRealMeasure_rightTranslate Γ K b μ (g, 1) (hμ (g, 1))) (F x)))
    rw [hF]
    have hmove := finiteLevelL2Pullback_translate Γ K b μ (g, 1) (hμ (g, 1)) (F x)
    change R (g, 1) (E (U (F x))) = E (U (Lp.compMeasurePreserving _
      (finiteLevelRealMeasure_rightTranslate Γ K b μ (g, 1) (hμ (g, 1))) (F x))) at hmove
    rw [← hmove, hF]
    have he := finiteLevelL2Extend_translate Γ K b μ (g, 1) (hμ (g, 1)) (B x)
    change R (g, 1) (E (B x)) = E (Lp.compMeasurePreserving _
      (finiteLevelTranslate_measurePreserving Γ K b μ (g, 1) (hμ (g, 1))) (B x)) at he
    rw [he]
    apply congrArg E
    change finiteLevelL2Restrict Γ K b μ (J (ρ g x)) = _
    rw [hJ]
    exact finiteLevelL2Restrict_translate Γ K b μ (g, 1) (hμ (g, 1)) (J x)

end Slice

variable [SecondCountableTopology A]
  (hA : (𝓝 (1 : A)).HasBasis
    (fun K : OpenSubgroup A => IsCompact (K : Set A)) (fun K => (K : Set A)))
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (ρ : G →* (V →L[ℂ] V))

include hA in
/-- A nonzero bounded intertwiner into the ambient quotient gives a nonzero bounded
intertwiner into a real quotient at some compact open finite level. -/
theorem exists_finiteLevelRealIntertwiner (J : V →L[ℂ] Lp ℂ 2 μ)
    (hne : J ≠ 0) (hJ : ∀ g v, J (ρ g v) = R (g, 1) (J v)) :
    ∃ (K : OpenSubgroup A) (_ : IsCompact (K : Set A)) (b : A),
      letI : MeasurableSpace (LeftCosetSpace (finiteLevelRealSubgroup Γ K b)) := borel _
      letI : BorelSpace (LeftCosetSpace (finiteLevelRealSubgroup Γ K b)) := ⟨rfl⟩
      let ν := finiteLevelRealMeasure Γ K b μ
      ∃ F : V →L[ℂ] Lp ℂ 2 ν, F ≠ 0 ∧
        ∀ g x, F (ρ g x) = Lp.compMeasurePreserving _
          (finiteLevelRealMeasure_rightTranslate Γ K b μ (g, 1) (hμ (g, 1))) (F x) := by
  have ⟨v, hv⟩ : ∃ v, J v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨K, hK, P, hP0, hPfix, hPcomm⟩ :=
    exists_finiteLevelAverage_ne_zero Γ μ hμ hA hv
  obtain ⟨b, hb⟩ := exists_finiteLevelL2Restrict_ne_zero Γ μ K hP0
  refine ⟨K, hK, b, ?_⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set A)
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace (LeftCosetSpace (finiteLevelRealSubgroup Γ K b)) := borel _
  let : BorelSpace (LeftCosetSpace (finiteLevelRealSubgroup Γ K b)) := ⟨rfl⟩
  apply restrict_intertwiner Γ μ hμ K b ρ (compactProbabilityHaar K) (P.comp J)
    (fun g x => (congrArg P (hJ g x)).trans (hPcomm g (J x))) (fun k x => hPfix k (J x)) v hb

end Langlands.Global.LeftCosetSpace
