import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalJacobian
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.ConstantTermSchwartz
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.IwasawaMeasure
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RegularCommutant
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed
import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Descent of regular orbital integrals to a standard Levi

Let `γ` be an element of a standard Levi `M` that is regular semisimple in the similitude
group `G`. The orbital integral of a Schwartz–Bruhat function `f` at `γ` on `G` equals the
orbital integral on `M` of the normalized constant term `f_P`, multiplied by the inverse square
root of the relative discriminant `|D_{G/M}(γ)|`. The quotient measures are the compatible
ones formed from the same Haar measure on the centralizer of `γ`, which lies in `M`. -/

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.TraceFormula Langlands.QuotientIntegration
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary)

section Centralizer

variable {C P}

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem mem_standardLevi_of_map_twistedCentralizer_eq {γ : C.standardLevi P}
    (h : (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ).map (C.standardLevi P).subtype =
      twistedCentralizer (MonoidHom.id C.G) γ.val)
    (g : twistedCentralizer (MonoidHom.id C.G) γ.val) : g.val ∈ C.standardLevi P := by
  have hg : g.val ∈ (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ).map
      (C.standardLevi P).subtype := by
    rw [h]
    exact g.property
  obtain ⟨m, -, hm⟩ := Subgroup.mem_map.mp hg
  rw [← hm]
  exact m.property

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem mem_twistedCentralizer_standardLevi_iff {γ m : C.standardLevi P} :
    m ∈ twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ ↔
      m.val ∈ twistedCentralizer (MonoidHom.id C.G) γ.val := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer, MonoidHom.id_apply, MonoidHom.id_apply,
    ← Subtype.val_inj]
  rfl

/-- When the centralizer of `γ` in `G` lies in the standard Levi, the two centralizers are
identified by the inclusion of the Levi. -/
def standardLeviCentralizerEquiv {γ : C.standardLevi P}
    (h : (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ).map (C.standardLevi P).subtype =
      twistedCentralizer (MonoidHom.id C.G) γ.val) :
    twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ ≃ₜ*
      twistedCentralizer (MonoidHom.id C.G) γ.val where
  toFun a := ⟨a.val.val, mem_twistedCentralizer_standardLevi_iff.mp a.property⟩
  invFun g := ⟨⟨g.val, mem_standardLevi_of_map_twistedCentralizer_eq h g⟩,
    mem_twistedCentralizer_standardLevi_iff.mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
@[simp] theorem standardLeviCentralizerEquiv_apply_val {γ : C.standardLevi P}
    (h : (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ).map (C.standardLevi P).subtype =
      twistedCentralizer (MonoidHom.id C.G) γ.val)
    (a : twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ) :
    (standardLeviCentralizerEquiv h a).val = a.val.val := rfl

end Centralizer

section Descent

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- The inclusion of the standard Levi as a continuous homomorphism. -/
def standardLeviInclusion : C.standardLevi P →ₜ* C.G :=
  ⟨(C.standardLevi P).subtype, continuous_subtype_val⟩

set_option maxHeartbeats 1000000 in
/-- **Descent of a regular orbital integral to a standard Levi.** Let `γ` be an element of
the standard Levi `M` that is regular semisimple in `G`. Take compatible quotient measures on
`Z_G(γ) \ G` and `Z_M(γ) \ M`, for the volume-one Haar measures of `G` and `M` and for Haar
measures on the two centralizers with the same image in `G`. Then both orbit functions are
integrable and `O_γ(f) = |D_{G/M}(γ)|^{-1/2} O^M_γ(f_P)` for the normalized constant term
`f_P`. -/
theorem orbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm (y : Fˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Fˣ) : F)) atTop (𝓝 0))
    (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) [FiniteDimensional F C.unitary.R]
    (γ : C.standardLevi P) (hreg : C.IsRegularSemisimple γ.val) (f : SchwartzBruhat C.G)
    (μH : Measure (twistedCentralizer (MonoidHom.id C.G) γ.val)) [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id C.G) γ.val)))
    (hνH : IsCompatible _ C.normalizedHaar μH νH)
    (μA : Measure (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ)) [μA.IsHaarMeasure]
    [μA.IsMulRightInvariant]
    (νA : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (C.standardLevi P)) γ)))
    (hνA : IsCompatible _ (C.leviHaar P) μA νA)
    (hmap : μA.map (fun z => z.val.val) = μH.map Subtype.val) :
    Integrable (twistedOrbitFunction (MonoidHom.id C.G) γ.val (f : C.G → ℂ)) νH ∧
      Integrable (twistedOrbitFunction (MonoidHom.id (C.standardLevi P)) γ
        (C.normalizedConstantTerm P (MonoidHom.id C.G) f)) νA ∧
      twistedOrbitalIntegral (MonoidHom.id C.G) γ.val νH f =
        ((Real.sqrt (C.relativeDiscriminantAbs P γ))⁻¹ : ℝ) *
          twistedOrbitalIntegral (MonoidHom.id (C.standardLevi P)) γ νA
            (C.normalizedConstantTerm P (MonoidHom.id C.G) f) := by
  let M := C.standardLevi P
  let A := twistedCentralizer (MonoidHom.id M) γ
  let H := twistedCentralizer (MonoidHom.id C.G) γ.val
  have : SecondCountableTopology C.G := C.secondCountableTopology_G
  let : νH.Regular := hνH.regular
  let : νA.Regular := hνA.regular
  have hH : IsClosed (H : Set C.G) :=
    isClosed_twistedCentralizer (MonoidHom.id C.G) continuous_id _
  have hA : IsClosed (A : Set M) :=
    isClosed_twistedCentralizer (MonoidHom.id M) continuous_id γ
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  -- The two centralizers and their Haar measures.
  have hcent := C.map_twistedCentralizer_eq P γ hreg
  let e := standardLeviCentralizerEquiv hcent
  let ι := C.standardLeviInclusion P
  have he' (a : A) : (e a).val = ι a.val := rfl
  have hemb : MeasurableEmbedding (Subtype.val : H → C.G) :=
    MeasurableEmbedding.subtype_coe hH.measurableSet
  have hmapH : μA.map e = μH := by
    have h1 : (μA.map e).map Subtype.val = μH.map Subtype.val := by
      have hem : Measurable (⇑e) := e.continuous.measurable
      rw [Measure.map_map continuous_subtype_val.measurable hem]
      exact hmap
    rw [← hemb.comap_map (μA.map e), h1, hemb.comap_map]
  -- The quotient measure on `Z_G(γ) \ G` in Iwasawa coordinates.
  let μN := C.parabolicRadicalHaar P
  let μK := C.compactHaar
  let μX := μN.prod μK
  let t : C.parabolicRadical P × C.K.subgroup → C.G := fun p => p.1.val * p.2.val
  have ht : Continuous t :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hG : C.normalizedHaar =
      (1 : ℝ≥0) • ((C.leviHaar P).prod μX).map (fun p : M × _ => ι p.1 * t p.2) := by
    rw [one_smul]
    exact C.normalizedHaar_eq_map_iwasawaMul P
  have : SecondCountableTopology (C.parabolicRadical P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology C.K.subgroup :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hν := quotientMeasure_eq_smul_map_product A H ι t hA hH ht e he' (C.leviHaar P)
    C.normalizedHaar μA μH hmapH μX νA νH hνA hνH 1 hG
  rw [one_smul] at hν
  let qmap := quotientProductMap A H ι t (fun a => he' a ▸ (e a).property)
  have hqc : Continuous qmap := continuous_quotientProductMap A H ι t ht _
  -- Integrability on `G`.
  let Φ := twistedOrbitFunction (MonoidHom.id C.G) γ.val (f : C.G → ℂ)
  let ΦM := twistedOrbitFunction (MonoidHom.id M) γ
    (C.normalizedConstantTerm P (MonoidHom.id C.G) f)
  have hΦ : Integrable Φ νH :=
    C.integrable_orbitFunction hreg νH f f.continuous f.hasCompactSupport
  have hΦ' : Integrable Φ ((νA.prod μX).map qmap) := hν ▸ hΦ
  let g := Φ ∘ qmap
  have hg : Integrable g (νA.prod μX) := hΦ'.comp_measurable hqc.measurable
  -- The discriminant.
  let c : ℝ := (Real.sqrt (C.relativeDiscriminantAbs P γ))⁻¹
  have hpos := C.relativeDiscriminantAbs_pos P he γ hreg
  have hsqrt : Real.sqrt (C.relativeDiscriminantAbs P γ) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  -- The fibre integrals.
  have hfibre (q : LeftQuotient A) (hq : Integrable (fun p => g (q, p)) μX) :
      (∫ p, g (q, p) ∂μX) = (c : ℂ) * ΦM q := by
    induction q using Quotient.inductionOn with
    | h a =>
      let x : M := a⁻¹ * γ * a
      let α := HaarModulus.normalizerConj (C.parabolicRadical P)
        ⟨(x⁻¹ : M).val, C.mem_normalizer_parabolicRadical P (x⁻¹ : M).property⟩
      let τ := twistedConjugationMap (⇑α)
      have hτ : Continuous τ := (α.continuous.inv).mul continuous_id
      let I (v : C.parabolicRadical P) : ℂ :=
        ∫ k : C.K.subgroup, f ((k : C.G)⁻¹ * x.val * v.val * k) ∂μK
      have hI : StronglyMeasurable I := by
        apply StronglyMeasurable.integral_prod_right
        have hcont : Continuous (fun p : C.parabolicRadical P × C.K.subgroup =>
            f ((p.2 : C.G)⁻¹ * x.val * p.1.val * p.2)) :=
          f.continuous.comp ((((continuous_subtype_val.comp continuous_snd).inv.mul
            continuous_const).mul (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp continuous_snd))
        exact hcont.stronglyMeasurable
      have hslice (u : C.parabolicRadical P) (k : C.K.subgroup) :
          g (leftQuotientMap A a, u, k) = f ((k : C.G)⁻¹ * x.val * (τ u).val * k) := by
        change f ((a.val * (u.val * k.val))⁻¹ * γ.val * (a.val * (u.val * k.val))) = _
        simp only [τ, α, x, twistedConjugationMap, Subgroup.coe_mul, Subgroup.coe_inv,
          HaarModulus.normalizerConj_apply]
        group
      have hT (r : ℕ) : LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r) ≠ 0 := by
        rw [C.det_id_sub_layerConj_conj P a γ r]
        exact C.det_id_sub_layerConj_ne_zero P γ hreg r
      have hpush := C.map_twistedConjugationMap_parabolicRadical P y hy x hT μN
      have hdisc : C.relativeDiscriminantAbs P γ =
          (C.parabolicModulus P x : ℝ) * (C.radicalJacobian P x : ℝ) ^ 2 := by
        rw [← C.relativeDiscriminantAbs_conj P he a γ, C.relativeDiscriminantAbs_eq_mul P he,
          C.parabolicModulus_eq_layerModulus P y hy]
      have hδ : (C.parabolicModulus P x : ℝ) ≠ 0 := by
        intro h0
        rw [hdisc, h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hJ : (C.radicalJacobian P x : ℝ) ≠ 0 := by
        intro h0
        rw [hdisc, h0] at hpos
        norm_num at hpos
      have hsq : Real.sqrt (C.relativeDiscriminantAbs P γ) =
          Real.sqrt (C.parabolicModulus P x) * (C.radicalJacobian P x : ℝ) := by
        rw [hdisc, Real.sqrt_mul (NNReal.coe_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _)]
      have hsδ : Real.sqrt (C.parabolicModulus P x) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hδ))).ne'
      have hcoef : (((C.radicalJacobian P x)⁻¹ : ℝ≥0) : ℝ) =
          c * Real.sqrt (C.parabolicModulus P x) := by
        simp only [c, hsq, NNReal.coe_inv]
        field_simp
      have hIK (v : C.parabolicRadical P) : I v = ∫ k in (C.K.subgroup : Set C.G),
          f (k⁻¹ * x.val * v.val * (MonoidHom.id C.G) k) ∂C.normalizedHaar :=
        C.integral_compactHaar (fun k => f (k⁻¹ * x.val * v.val * k))
      calc (∫ p, g (Quotient.mk _ a, p) ∂μX) = ∫ u, I (τ u) ∂μN := by
            rw [integral_prod _ hq]
            exact integral_congr_ae (Eventually.of_forall fun u =>
              integral_congr_ae (Eventually.of_forall fun k => hslice u k))
        _ = ∫ v, I v ∂(μN.map τ) :=
            (integral_map hτ.measurable.aemeasurable hI.aestronglyMeasurable).symm
        _ = ((((C.radicalJacobian P x)⁻¹ : ℝ≥0) : ℝ) : ℂ) * ∫ v, I v ∂μN := by
            rw [hpush, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
        _ = (c : ℂ) * ΦM (Quotient.mk _ a) := by
            change _ = (c : ℂ) * C.normalizedConstantTerm P (MonoidHom.id C.G) f x
            rw [normalizedConstantTerm, integral_congr_ae (Eventually.of_forall hIK), hcoef,
              Complex.ofReal_mul, mul_assoc]
  -- Integrability on `M` and the descent identity.
  have hae : ∀ᵐ q ∂νA, (∫ p, g (q, p) ∂μX) = (c : ℂ) * ΦM q :=
    hg.prod_right_ae.mono fun q hq => hfibre q hq
  have hΦM : Integrable ΦM νA := by
    refine (hg.integral_prod_left.const_mul
      ((Real.sqrt (C.relativeDiscriminantAbs P γ) : ℝ) : ℂ)).congr (hae.mono fun q hq => ?_)
    dsimp only
    rw [hq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt, Complex.ofReal_one,
      one_mul]
  refine ⟨hΦ, hΦM, ?_⟩
  change (∫ q, Φ q ∂νH) = (c : ℂ) * ∫ q, ΦM q ∂νA
  rw [hν, integral_map hqc.measurable.aemeasurable hΦ'.aestronglyMeasurable]
  change (∫ p, g p ∂(νA.prod μX)) = _
  rw [integral_prod _ hg, integral_congr_ae hae, integral_const_mul]

end Descent

end SimilitudeModel

end Langlands.BaseChange.Unitary
