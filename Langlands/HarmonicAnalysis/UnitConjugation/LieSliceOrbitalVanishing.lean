import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.Distribution.PrincipalOrbitIntegrals
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing

/-! # Regular orbital vanishing on a Lie algebra slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology
open scoped ENNReal NNReal

universe u v

private theorem conjugationCentralizer_isClosed {R : Type v} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (x : R) :
    IsClosed (conjugationCentralizer x : Set Rˣ) := by
  change IsClosed {g : Rˣ | g ∈ conjugationCentralizer x}
  simp only [mem_conjugationCentralizer_iff]
  exact isClosed_eq (Units.continuous_val.mul continuous_const)
    (continuous_const.mul Units.continuous_val)

section Slice

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) [IsTopologicalRing B]
  [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] (U : Set B)

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)

/-- For a compatible pair of tests obtained by principal averaging, vanishing of ambient
regular orbital integrals implies vanishing on the slice. -/
theorem regularOrbitalVanishing_of_principalSliceAveraging
    (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (hReg : ∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    (μH₀ : Measure Bˣ) [μH₀.IsHaarMeasure]
    (P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat Ω) (hSurj : Surjective P)
    (hP : ∀ a (g : Aˣ) (y : U), P a (sliceConjugationToSaturation B U (g, y)) =
      ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μH₀)
    (a : SchwartzBruhat (Aˣ × U))
    (hVan : RegularOrbitalVanishing F A (SchwartzBruhat.extendZero hΩ.2 (P a))) :
    RegularOrbitalVanishing F B (SchwartzBruhat.extendZero hU.2
      (Distribution.partialApplyFst (Distribution.ofMeasure μG) a)) := by
  intro x hx _ _ μH _ μT _ _ νH hνH hconvH
  rw [orbitalDistribution_apply]
  by_cases hxU : x ∈ U
  · let S := conjugationCentralizer x.val
    let T := conjugationCentralizer x
    have hS : IsClosed (S : Set Aˣ) := conjugationCentralizer_isClosed x.val
    have hT : IsClosed (T : Set Bˣ) := conjugationCentralizer_isClosed x
    let : LocallyCompactSpace S := hS.locallyCompactSpace
    let : SecondCountableTopology S := inferInstanceAs (SecondCountableTopology ↥(S : Set Aˣ))
    let : MeasurableSpace (LeftQuotient S) := borel _
    let : BorelSpace (LeftQuotient S) := ⟨rfl⟩
    let e := sliceConjugationCentralizerEquiv B x (fun g hg =>
      hTransport g x x hxU hxU (by
        rw [conjugationHomeomorph_eq_smul]
        exact (mem_conjugationCentralizer_iff_smul _ _).mp hg))
    let μS : Measure S := μT.map e
    let : μS.IsHaarMeasure := e.isHaarMeasure_map μT
    let : μS.IsMulRightInvariant := isMulRightInvariant_map e μT
    let : μS.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μS
    have hMeasure : μS.map Subtype.val =
        μT.map (fun t : T => Units.map B.val.toMonoidHom t.val) := by
      have he : Measurable (e : T → S) := e.continuous.measurable
      exact Measure.map_map continuous_subtype_val.measurable he
    obtain ⟨νG, hνG⟩ := compatibleMeasureExists S hS μG μS
    obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction S hS μS
    let y : U := ⟨x, hxU⟩
    have hConj (g : Aˣ) : ((g⁻¹ : Aˣ) : A) * x.val * (g : A) =
        (sliceConjugationToSaturation B U (g⁻¹, y)).val := by simp [y]
    let ξ : LeftQuotient T → U :=
      descend T (fun h => conjugationHomeomorphOn U hInv h⁻¹ y) (by
        intro t h
        have ht : conjugationHomeomorph t.val⁻¹ x = x := by
          rw [conjugationHomeomorph_eq_smul]
          exact (mem_conjugationCentralizer_iff_smul _ _).mp (T.inv_mem t.property)
        apply Subtype.ext
        change conjugationHomeomorph (t.val * h)⁻¹ x = conjugationHomeomorph h⁻¹ x
        rw [mul_inv_rev, conjugationHomeomorph_mul, ht])
    have hξ (b : SchwartzBruhat U) :
        orbitalIntegrand x (SchwartzBruhat.extendZero hU.2 b) = fun q => b (ξ q) := by
      funext q
      induction q using Quotient.inductionOn with
      | _ h =>
        rw [orbitalIntegrand_mk]
        have he : ((h⁻¹ : Bˣ) : B) * x * (h : B) =
            (conjugationHomeomorphOn U hInv h⁻¹ y).val := by simp [y]
        rw [he, SchwartzBruhat.extendZero_apply_subtype]
        rfl
    let c : ℝ≥0 := haarScalarFactor μH μH₀
    have hscale : μH = c • μH₀ := isMulLeftInvariant_eq_smul μH μH₀
    have hc : ((c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr
        (haarScalarFactor_pos_of_isHaarMeasure μH μH₀).ne')
    let φ (a' : SchwartzBruhat (Aˣ × U)) :=
      orbitalIntegrand x.val (SchwartzBruhat.extendZero hΩ.2 (P a'))
    have hTransfer (a' : SchwartzBruhat (Aˣ × U)) :
        Integrable (φ a') νG ∧ ((c : ℝ) : ℂ) * (∫ q, φ a' q ∂νG) =
          ∫ q, Distribution.partialApplyFst (Distribution.ofMeasure μG) a' (ξ q) ∂νH := by
      have hm : Measurable (φ a') := by
        unfold φ orbitalIntegrand
        apply measurable_descend hS
        exact ((SchwartzBruhat.extendZero hΩ.2 (P a')).continuous.comp
          ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val)).measurable
      have hFiber (g : Aˣ) :
          ((c : ℝ) : ℂ) * φ a' (leftQuotientMap S g) =
            ∫ h, a' (g⁻¹ * Units.map B.val.toMonoidHom h, ξ (leftQuotientMap T h)) ∂μH := by
        unfold φ
        rw [leftQuotientMap_apply, orbitalIntegrand_mk, hConj,
          SchwartzBruhat.extendZero_apply_subtype, hP, hscale,
          integral_smul_nnreal_measure]
        simp only [leftQuotientMap_apply, ξ, descend_mk, NNReal.smul_def, Complex.real_smul]
      obtain ⟨hi, he⟩ := SchwartzBruhat.principalOrbitIntegral_eq
        (Units.map B.val.toMonoidHom) (continuous_subtype_val.units_map B.val.toMonoidHom)
        hS hT hνG hνH hMeasure hρ ξ
        (fun b => hξ b ▸ hconvH (SchwartzBruhat.extendZero hU.2 b))
        a' _ (measurable_const.mul hm) hFiber
      change (∫ q, ((c : ℝ) : ℂ) * φ a' q ∂νG) = _ at he
      rw [integral_const_mul] at he
      exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hi, he⟩
    have hconvG : OrbitalIntegralConverges x.val νG := by
      intro f
      obtain ⟨a', ha'⟩ := hSurj (SchwartzBruhat.restrictClosed hΩ.1 f)
      have hEq : orbitalIntegrand x.val f = φ a' := by
        funext q
        induction q using Quotient.inductionOn with
        | _ g =>
          unfold φ
          rw [orbitalIntegrand_mk, orbitalIntegrand_mk, ha', hConj,
            SchwartzBruhat.extendZero_apply_subtype, SchwartzBruhat.restrictClosed_apply]
      rw [hEq]
      exact (hTransfer a').1
    have hZero := hVan x.val (hReg x hxU hx) μG μS νG hνG hconvG
    rw [orbitalDistribution_apply] at hZero
    rw [hξ, ← (hTransfer a).2]
    change ((c : ℝ) : ℂ) * (∫ q, φ a q ∂νG) = 0
    rw [show (∫ q, φ a q ∂νG) = 0 from hZero, mul_zero]
  · have hZero : orbitalIntegrand x (SchwartzBruhat.extendZero hU.2
        (Distribution.partialApplyFst (Distribution.ofMeasure μG) a)) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ g =>
        rw [orbitalIntegrand_mk]
        apply SchwartzBruhat.extendZero_apply_of_not_mem
        intro hg
        have he : conjugationHomeomorph g (conjugationHomeomorph g⁻¹ x) = x := by
          rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
        exact hxU (he ▸ hInv g _ (by simpa using hg))
    simp only [hZero, Pi.zero_apply, integral_zero]

end Slice

/-- Regular orbital vanishing transfers from a principal pushforward to the
Haar average of any preimage under the pushforward. -/
def LieSliceOrbitalVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (B : Subalgebra F A) [IsTopologicalRing B]
    [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
    [MeasurableSpace Bˣ] [BorelSpace Bˣ] (U : Set B),
    let Ω := conjugationSaturation (Subtype.val '' U : Set A)
    ∀ (hU : IsClopen U) (hΩ : IsClopen Ω)
      (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U),
      (∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
        conjugationHomeomorph g x.val = y.val → (g : A) ∈ B) →
      (∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A) →
      ∀ (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG.IsInvInvariant]
        (μH₀ : Measure Bˣ) [μH₀.IsHaarMeasure]
        (P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat Ω),
        Surjective P →
        (∀ a (g : Aˣ) (y : U), P a (sliceConjugationToSaturation B U (g, y)) =
          ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μH₀) →
        ∀ (a : SchwartzBruhat (Aˣ × U)),
          RegularOrbitalVanishing F A (SchwartzBruhat.extendZero hΩ.2 (P a)) →
          RegularOrbitalVanishing F B (SchwartzBruhat.extendZero hU.2
            (Distribution.partialApplyFst (Distribution.ofMeasure μG) a))

theorem lieSliceOrbitalVanishing : LieSliceOrbitalVanishingStatement.{u, v} := by
  intro F _ A _ _ _ _ _ _ _ _ _ _ B _ _ _ _ _ U
  dsimp only
  exact regularOrbitalVanishing_of_principalSliceAveraging B U

end Langlands.HarmonicAnalysis.UnitConjugation
