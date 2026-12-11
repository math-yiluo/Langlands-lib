import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedRadical
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Descent
import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Descent of twisted orbital integrals to a standard Levi

Let `D` be an unramified similitude datum with cyclic action `θ` on `G_L`, `P` a standard Levi
shape of the base model with scalar extension `PL` and Levi `M_L`, `γ` a regular semisimple
element of the base Levi and `δ ∈ M_L` with `D.IsLeviNormOf P γ δ`. The twisted orbital integral
of a Schwartz–Bruhat function `φ` at `δ` on `G_L` equals the twisted orbital integral on `M_L`
of the normalized twisted constant term `φ_P`, multiplied by the inverse square root of the
relative discriminant `|D_{G/M}(γ)|` of `γ` over `F` [Labesse, Astérisque 257 (1999),
pp. 90–91]. -/

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.TraceFormula Langlands.QuotientIntegration
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (P : StandardLeviShape D.base.unitary)

/-! ### The two twisted centralizers -/

section Centralizer

variable {D P}

theorem mem_upperLevi_of_map_twistedCentralizer_eq
    {δ : D.upper.standardLevi (D.upperLeviShape P)}
    (h : (twistedCentralizer (D.leviAction P) δ).map
        (D.upper.standardLevi (D.upperLeviShape P)).subtype =
      twistedCentralizer D.action.toMonoidHom δ.val)
    (g : twistedCentralizer D.action.toMonoidHom δ.val) :
    g.val ∈ D.upper.standardLevi (D.upperLeviShape P) := by
  have hg : g.val ∈ (twistedCentralizer (D.leviAction P) δ).map
      (D.upper.standardLevi (D.upperLeviShape P)).subtype := by
    rw [h]
    exact g.property
  obtain ⟨m, -, hm⟩ := Subgroup.mem_map.mp hg
  rw [← hm]
  exact m.property

theorem mem_twistedCentralizer_leviAction_iff {δ m : D.upper.standardLevi (D.upperLeviShape P)} :
    m ∈ twistedCentralizer (D.leviAction P) δ ↔
      m.val ∈ twistedCentralizer D.action.toMonoidHom δ.val := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer, ← Subtype.val_inj]
  rfl

/-- When the twisted centralizer of `δ` in `G_L` lies in the Levi, the two twisted
centralizers are identified by the inclusion of the Levi. -/
def leviTwistedCentralizerEquiv {δ : D.upper.standardLevi (D.upperLeviShape P)}
    (h : (twistedCentralizer (D.leviAction P) δ).map
        (D.upper.standardLevi (D.upperLeviShape P)).subtype =
      twistedCentralizer D.action.toMonoidHom δ.val) :
    twistedCentralizer (D.leviAction P) δ ≃ₜ* twistedCentralizer D.action.toMonoidHom δ.val where
  toFun a := ⟨a.val.val, mem_twistedCentralizer_leviAction_iff.mp a.property⟩
  invFun g := ⟨⟨g.val, mem_upperLevi_of_map_twistedCentralizer_eq h g⟩,
    mem_twistedCentralizer_leviAction_iff.mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Centralizer

/-- The inclusion of the scalar-extended standard Levi as a continuous homomorphism. -/
def upperLeviInclusion : D.upper.standardLevi (D.upperLeviShape P) →ₜ* D.upper.G :=
  ⟨(D.upper.standardLevi (D.upperLeviShape P)).subtype, continuous_subtype_val⟩

attribute [local instance] upperMatrixModule upperMatrix_isScalarTower finiteDimensional_baseMatrix
  free_upperMatrix finite_upperMatrix finiteDimensional_upperMatrix

omit [NeZero n] in
/-- If the product over the layers below `n` of `|det_F(1 - Φ)|` is nonzero, `1 - Φ` is
invertible on every skew-adjoint layer: the layers from `n` on vanish. -/
theorem det_id_sub_twistedLayerMap_ne_zero (y : D.upper.standardLevi (D.upperLeviShape P))
    (h : ∏ r ∈ Finset.range n, residueAbsoluteNNReal F (LinearMap.det (LinearMap.id -
      (D.twistedLayerMap (D.upper.matrixUnit y.val)).restrict
        (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY))) ≠ 0) (r : ℕ) :
    LinearMap.det (LinearMap.id - (D.twistedLayerMap (D.upper.matrixUnit y.val)).restrict
      (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY)) ≠ 0 := by
  by_cases hr : r < n
  · intro h0
    apply h
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by rw [h0, map_zero])
  · have : Subsingleton (D.upper.ringSkewLayerScalars (D.upperLeviShape P) F r) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx := D.upper.ringUpperBlocks_of_mem_ringSkewLayer (D.upperLeviShape P) x.property
      have hy := D.upper.ringUpperBlocks_of_mem_ringSkewLayer (D.upperLeviShape P) y.property
      rw [D.upper.ringUpperBlocks_eq_bot_of_le (D.upperLeviShape P) (not_lt.mp hr)] at hx hy
      rw [(Submodule.mem_bot _).mp hx, (Submodule.mem_bot _).mp hy]
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact one_ne_zero

section Descent

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

set_option maxHeartbeats 1600000 in
/-- **Descent of a twisted orbital integral to a standard Levi.** Let `γ` be a regular
semisimple element of the base Levi and `δ` an element of the scalar-extended Levi `M_L` with
`D.IsLeviNormOf P γ δ`. Take compatible quotient measures on `Z_θ(δ) \ G_L` and
`Z_θ(δ) \ M_L`, for the volume-one Haar measures of `G_L` and `M_L` and for Haar measures on
the two twisted centralizers with the same image in `G_L`. Then both twisted orbit functions are
integrable and `O_{δθ}(φ) = |D_{G/M}(γ)|^{-1/2} O^{M}_{δθ}(φ_P)` for the normalized twisted
constant term `φ_P`. Here `yS` is a unit of `L` with contracting powers and `he` says that the
coefficient conjugation of the base model is nontrivial. -/
theorem twistedOrbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm (yS : D.extension.Lˣ)
    (hy : Tendsto (fun j : ℕ => D.upper.scalar ((yS ^ j : D.extension.Lˣ) : D.extension.L))
      atTop (𝓝 0))
    (hk : Continuous (algebraMap F D.extension.L))
    (he : ∃ a : D.base.M, D.base.unitary.coefficientConjugation a ≠ a)
    (γ : D.base.standardLevi P) (δ : D.upper.standardLevi (D.upperLeviShape P))
    (hreg : D.base.IsRegularSemisimple γ.val) (hN : D.IsLeviNormOf P γ δ)
    (φ : SchwartzBruhat D.upper.G)
    (μH : Measure (twistedCentralizer D.action.toMonoidHom δ.val)) [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (twistedCentralizer D.action.toMonoidHom δ.val)))
    (hνH : IsCompatible _ D.upper.normalizedHaar μH νH)
    (μA : Measure (twistedCentralizer (D.leviAction P) δ)) [μA.IsHaarMeasure]
    [μA.IsMulRightInvariant]
    (νA : Measure (LeftQuotient (twistedCentralizer (D.leviAction P) δ)))
    (hνA : IsCompatible _ (D.upper.leviHaar (D.upperLeviShape P)) μA νA)
    (hmap : μA.map (fun z => z.val.val) = μH.map Subtype.val) :
    Integrable (twistedOrbitFunction D.action.toMonoidHom δ.val (φ : D.upper.G → ℂ)) νH ∧
      Integrable (twistedOrbitFunction (D.leviAction P) δ
        (D.upper.normalizedConstantTerm (D.upperLeviShape P) D.action.toMonoidHom φ)) νA ∧
      twistedOrbitalIntegral D.action.toMonoidHom δ.val νH φ =
        ((Real.sqrt (D.base.relativeDiscriminantAbs P γ))⁻¹ : ℝ) *
          twistedOrbitalIntegral (D.leviAction P) δ νA
            (D.upper.normalizedConstantTerm (D.upperLeviShape P) D.action.toMonoidHom φ) := by
  let C := D.upper
  let PL := D.upperLeviShape P
  let M := C.standardLevi PL
  let A := twistedCentralizer (D.leviAction P) δ
  let H := twistedCentralizer D.action.toMonoidHom δ.val
  let : νH.Regular := hνH.regular
  let : νA.Regular := hνA.regular
  have hθM : Continuous (D.leviAction P) :=
    (D.continuous_action.comp continuous_subtype_val).subtype_mk _
  have hH : IsClosed (H : Set C.G) :=
    isClosed_twistedCentralizer D.action.toMonoidHom D.continuous_action _
  have hA : IsClosed (A : Set M) := isClosed_twistedCentralizer (D.leviAction P) hθM δ
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  -- The two twisted centralizers and their Haar measures.
  have hcent := D.map_twistedCentralizer_leviAction_eq P hreg hN
  let e := leviTwistedCentralizerEquiv hcent
  let ι := D.upperLeviInclusion P
  have he' (a : A) : (e a).val = ι a.val := rfl
  have hemb : MeasurableEmbedding (Subtype.val : H → C.G) :=
    MeasurableEmbedding.subtype_coe hH.measurableSet
  have hmapH : μA.map e = μH := by
    have h1 : (μA.map e).map Subtype.val = μH.map Subtype.val := by
      have hem : Measurable (⇑e) := e.continuous.measurable
      rw [Measure.map_map continuous_subtype_val.measurable hem]
      exact hmap
    rw [← hemb.comap_map (μA.map e), h1, hemb.comap_map]
  -- The quotient measure on `Z_θ(δ) \ G_L` in Iwasawa coordinates.
  let μN := C.parabolicRadicalHaar PL
  let μK := C.compactHaar
  let μX := μN.prod μK
  let t : C.parabolicRadical PL × C.K.subgroup → C.G := fun p => p.1.val * p.2.val
  have ht : Continuous t :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hG : C.normalizedHaar =
      (1 : ℝ≥0) • ((C.leviHaar PL).prod μX).map (fun p : M × _ => ι p.1 * t p.2) := by
    rw [one_smul]
    exact C.normalizedHaar_eq_map_iwasawaMul PL
  have : SecondCountableTopology (C.parabolicRadical PL) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology C.K.subgroup :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hν := quotientMeasure_eq_smul_map_product A H ι t hA hH ht e he' (C.leviHaar PL)
    C.normalizedHaar μA μH hmapH μX νA νH hνA hνH 1 hG
  rw [one_smul] at hν
  let qmap := quotientProductMap A H ι t (fun a => he' a ▸ (e a).property)
  have hqc : Continuous qmap := continuous_quotientProductMap A H ι t ht _
  -- Integrability on `G_L`.
  let Φ := twistedOrbitFunction D.action.toMonoidHom δ.val (φ : C.G → ℂ)
  let ΦM := twistedOrbitFunction (D.leviAction P) δ
    (C.normalizedConstantTerm PL D.action.toMonoidHom φ)
  have hΦ : Integrable Φ νH :=
    D.integrable_twistedOrbitFunction (D.isRegularSemisimple_norm P hreg hN) νH φ φ.continuous
      φ.hasCompactSupport
  have hΦ' : Integrable Φ ((νA.prod μX).map qmap) := hν ▸ hΦ
  let g := Φ ∘ qmap
  have hg : Integrable g (νA.prod μX) := hΦ'.comp_measurable hqc.measurable
  -- The discriminant.
  let c : ℝ := (Real.sqrt (D.base.relativeDiscriminantAbs P γ))⁻¹
  have hpos := D.base.relativeDiscriminantAbs_pos P he γ hreg
  have hsqrt : Real.sqrt (D.base.relativeDiscriminantAbs P γ) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hdisc := D.base.relativeDiscriminantAbs_eq_mul P he γ
  have hδ0 : (D.base.layerModulus P γ : ℝ) ≠ 0 := by
    intro h0
    rw [hdisc, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hJ0 : (D.base.radicalJacobian P γ : ℝ) ≠ 0 := by
    intro h0
    rw [hdisc, h0] at hpos
    norm_num at hpos
  have hsq : Real.sqrt (D.base.relativeDiscriminantAbs P γ) =
      Real.sqrt (D.base.layerModulus P γ) * (D.base.radicalJacobian P γ : ℝ) := by
    rw [hdisc, Real.sqrt_mul (NNReal.coe_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _)]
  have hsδ : Real.sqrt (D.base.layerModulus P γ) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hδ0))).ne'
  -- The fibre integrals.
  have hfibre (q : LeftQuotient A) (hq : Integrable (fun p => g (q, p)) μX) :
      (∫ p, g (q, p) ∂μX) = (c : ℂ) * ΦM q := by
    induction q using Quotient.inductionOn with
    | h a =>
      let y : M := a⁻¹ * δ * D.leviAction P a
      obtain ⟨cu, hcu, hNy⟩ := D.exists_orderedNorm_eq_of_isLeviNormOf P hN a
      have hJy := D.prod_det_id_sub_twistedLayerMap_eq P he y γ hcu hNy
        (fun r _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY)
      have hmody : C.parabolicModulus PL y = D.base.layerModulus P γ := by
        have : Invertible (2 : D.extension.L) := D.invertibleTwoExtension
        rw [C.ring_parabolicModulus_eq_layerModulus PL F yS hy hk y]
        exact D.ringLayerModulus_eq_layerModulus P he y γ hcu hNy
      have hT := D.det_id_sub_twistedLayerMap_ne_zero P y (by
        rw [hJy]
        exact fun h0 => hJ0 (by rw [h0, NNReal.coe_zero]))
      let αN := subgroupAutomorphism _ (D.leviTwist P y) (D.leviTwist_mem_parabolicRadical_iff P y)
      let τ := twistedConjugationMap (⇑αN)
      have hτ : Continuous τ := (αN.continuous.inv).mul continuous_id
      let θN := D.radicalAction P
      let I (v : C.parabolicRadical PL) : ℂ :=
        ∫ k : C.K.subgroup, φ ((k : C.G)⁻¹ * y.val * v.val * D.action.toMonoidHom k) ∂μK
      have hI : StronglyMeasurable I := by
        apply StronglyMeasurable.integral_prod_right
        have hcont : Continuous (fun p : C.parabolicRadical PL × C.K.subgroup =>
            φ ((p.2 : C.G)⁻¹ * y.val * p.1.val * D.action.toMonoidHom p.2)) :=
          φ.continuous.comp ((((continuous_subtype_val.comp continuous_snd).inv.mul
            continuous_const).mul (continuous_subtype_val.comp continuous_fst)).mul
            (D.continuous_action.comp (continuous_subtype_val.comp continuous_snd)))
        exact hcont.stronglyMeasurable
      have hslice (u : C.parabolicRadical PL) (k : C.K.subgroup) :
          g (leftQuotientMap A a, u, k) =
            φ ((k : C.G)⁻¹ * y.val * (τ (θN u)).val * D.action.toMonoidHom k) := by
        have hτu : (τ (θN u)).val = (y.val⁻¹ * u.val * y.val)⁻¹ * D.action u.val := by
          change (D.leviTwist P y (D.action u.val))⁻¹ * D.action u.val = _
          rw [leviTwist_apply, MulEquiv.symm_apply_apply, InvMemClass.coe_inv, inv_inv]
        have hyv : y.val = a.val⁻¹ * δ.val * D.action a.val := rfl
        rw [hτu, hyv]
        change φ ((a.val * (u.val * k.val))⁻¹ * δ.val *
          D.action (a.val * (u.val * k.val))) = _
        simp only [MulEquiv.coe_toMonoidHom, map_mul]
        group
      have hcoef : (((∏ r ∈ Finset.range n, residueAbsoluteNNReal F
          (LinearMap.det (LinearMap.id - (D.twistedLayerMap (C.matrixUnit y.val)).restrict
            (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY))))⁻¹ : ℝ≥0) :
            ℝ) = c * Real.sqrt (C.parabolicModulus PL y) := by
        rw [hJy, hmody]
        simp only [c, hsq, NNReal.coe_inv]
        field_simp
      have hIK (v : C.parabolicRadical PL) : I v = ∫ k in (C.K.subgroup : Set C.G),
          φ (k⁻¹ * y.val * v.val * D.action.toMonoidHom k) ∂C.normalizedHaar :=
        C.integral_compactHaar (fun k => φ (k⁻¹ * y.val * v.val * D.action.toMonoidHom k))
      have hθN : Measurable θN := θN.continuous.measurable
      calc (∫ p, g (Quotient.mk _ a, p) ∂μX) = ∫ u, (I ∘ τ) (θN u) ∂μN := by
            rw [integral_prod _ hq]
            exact integral_congr_ae (Eventually.of_forall fun u =>
              integral_congr_ae (Eventually.of_forall fun k => hslice u k))
        _ = ∫ u, (I ∘ τ) u ∂(μN.map θN) :=
            (integral_map hθN.aemeasurable
              (hI.comp_measurable hτ.measurable).aestronglyMeasurable).symm
        _ = ∫ u, I (τ u) ∂μN := by rw [D.map_radicalAction P]; rfl
        _ = ∫ v, I v ∂(μN.map τ) :=
            (integral_map hτ.measurable.aemeasurable hI.aestronglyMeasurable).symm
        _ = ((((∏ r ∈ Finset.range n, residueAbsoluteNNReal F
              (LinearMap.det (LinearMap.id - (D.twistedLayerMap (C.matrixUnit y.val)).restrict
                (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY))))⁻¹ : ℝ≥0) :
                ℝ) : ℂ) * ∫ v, I v ∂μN := by
            rw [D.map_twistedConjugationMap_leviTwist P yS hy hk y hT μN,
              integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
        _ = (c : ℂ) * ΦM (Quotient.mk _ a) := by
            change _ = (c : ℂ) * C.normalizedConstantTerm PL D.action.toMonoidHom φ y
            rw [SimilitudeModel.normalizedConstantTerm, integral_congr_ae (Eventually.of_forall hIK),
              hcoef, Complex.ofReal_mul, mul_assoc]
  -- Integrability on `M_L` and the descent identity.
  have hae : ∀ᵐ q ∂νA, (∫ p, g (q, p) ∂μX) = (c : ℂ) * ΦM q :=
    hg.prod_right_ae.mono fun q hq => hfibre q hq
  have hΦM : Integrable ΦM νA := by
    refine (hg.integral_prod_left.const_mul
      ((Real.sqrt (D.base.relativeDiscriminantAbs P γ) : ℝ) : ℂ)).congr (hae.mono fun q hq => ?_)
    dsimp only
    rw [hq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt, Complex.ofReal_one,
      one_mul]
  refine ⟨hΦ, hΦM, ?_⟩
  change (∫ q, Φ q ∂νH) = (c : ℂ) * ∫ q, ΦM q ∂νA
  rw [hν, integral_map hqc.measurable.aemeasurable hΦ'.aestronglyMeasurable]
  change (∫ p, g p ∂(νA.prod μX)) = _
  rw [integral_prod _ hg, integral_congr_ae hae, integral_const_mul]

end Descent

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
