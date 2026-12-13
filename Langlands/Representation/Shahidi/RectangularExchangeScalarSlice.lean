import Langlands.Representation.Shahidi.RectangularExchangeSquareSupport
import Langlands.Representation.Shahidi.IntertwiningPadicFunctional

/-! # Scalar evaluation of the rectangular exchange with a Whittaker functional -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker
open scoped NNReal ENNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixSecondCountable (a b : ℕ) :
    SecondCountableTopology (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → F.Carrier))
private local instance matrixBorel (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → F.Carrier))
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k
private local instance glSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F.Carrier) := (T).generalLinearSecondCountableTopology k
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _
private local instance glBorel (k : ℕ) : BorelSpace (GeneralLinear k F.Carrier) := ⟨rfl⟩

variable (m d : ℕ)

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "bRank" => (d + 1 + (m + 1))
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Gb" => GeneralLinear (d + 1 + (m + 1)) F.Carrier
local notation "Gt" => GeneralLinear ((m + 1) + (d + 1 + (m + 1))) F.Carrier
local notation "YMat" => Matrix (Fin (d + 1)) (Fin (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Front" => Matrix (Fin (d + 1 + (m + 1))) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r bRank F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier
local notation "hr" => Nat.succ_pos m
local notation "hbRank" => Nat.succ_pos (d + 1 + m)

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

local notation "μY" => rectangularMeasure ν c r
local notation "μM" => rectangularMeasure ν r r
local notation "μF" => rectangularMeasure ν bRank r
local notation "η" => rectangularExchangePivotHaar F m ν
variable (s : ℂ) (L₂ : glFunctionals ψ (d + 1 + m) π₂)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hbRank s π₁ π₂
local notation "ρ" => pairRepresentation hr hbRank π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "Λ" => pairFunctional ℓ₁ L₂.val
set_option quotPrecheck false in
local notation "δ[" g "]" => ((T).determinantNorm r g : ℝ≥0) ^ c

/-- The scalar source integrand before integrating either the square target
coordinate or the original intertwining coordinate. -/
def rectangularExchangeScalarSlice (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂)
    (X : XMat) (z : Mat × Front) : ℂ :=
  Λ (E f (w * intertwiningUnipotent r bRank F.Carrier z.2 *
    (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X z.1))))

local notation "S" => rectangularExchangeScalarSlice F m d π₁ π₂ ℓ₁ ψ s L₂

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 3700 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Joint integrability and the scalar exchange identity before applying any
functional to the representing vector of the intertwiner. -/
theorem rectangularExchangeScalarSlice_integral
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (X : XMat)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : SchwartzBruhat Front)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hI : Integrable (fun g => rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X) η) :
    Integrable (S f X) ((μM).prod μF) ∧
      (∫ z, S f X z ∂(μM).prod μF) = (ω₁ (-1) : ℂ) *
        (∫ g, rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X ∂η) *
        ∫ Z, rectangularExchangePhasedCutoff F m d ψ φ Z ∂μF := by
  let a := (ω₁ (-1) : ℂ)
  let W (g : G) := rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X
  let k := rectangularExchangePhasedCutoff F m d ψ φ
  let δc (g : G) : ℂ := ((δ[g] : ℝ) : ℂ)
  let q (g : G) := a * W g / δc g
  let U (B : Mat) := w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)
  let H (z : (YMat × Mat) × Mat) :=
    Λ (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows z.1.1 z.2) * U z.1.2))
  have hδ (g : G) : δc g ≠ 0 := by
    change (((δ[g] : ℝ) : ℂ)) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast pow_ne_zero c ((T).determinantNorm r g).ne_zero)
  have hq : (fun g => δc g * q g) = fun g => a * W g := by
    funext g
    dsimp only [q]
    rw [mul_div_left_comm, div_self (hδ g), mul_one]
  have hδm : Measurable δc := by
    change Measurable (fun g : G => (((δ[g] : ℝ) : ℂ)))
    have h := Units.continuous_val.comp ((T).determinantNormContinuous r).continuous
    exact (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (h.pow c))).measurable
  have hqm : Measurable q := (measurable_const.mul
    ((continuous_rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ hπ₁ hπ₂ s).comp
      (continuous_id.prodMk continuous_const)).measurable).div hδm
  have hk := continuous_rectangularExchangePhasedCutoff F m d ψ φ
  have hki : Integrable k μF := hk.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hprod := rectangularExchange_affine_productIntegral F m d ν X q k hqm hk.measurable hki
    (show Integrable (fun g => δc g * q g) η by rw [hq]; exact hI.const_mul a)
  have hinv := rectangularExchange_integral_pivot F m ((μY).prod μM) ν H (by
    intro z hz
    exact (congrArg Λ (rectangularExchange_eval_singular F m d π₁ π₂ s v₁ v₂ f φ hf
      z.1.1 z.2 X z.1.2 hz)).trans (map_zero Λ))
  have he : (fun z : (YMat × Mat) × G => equalRankDeterminantDensity F m z.2 • H (z.1, z.2.val)) =
      rectangularExchangeAffineIntegrand F m d X q k := by
    funext z
    rcases z with ⟨⟨Y, B⟩, g⟩
    simp only [H, U, rectangularExchangeAffineIntegrand, rectangularExchangeAffineEquiv_apply]
    rw [rectangularExchange_scalarIntegrand_whittaker F m d π₁ π₂ s v₁ v₂ ψ ℓ₁ L₂ f φ hf ω₁ hω]
    change ((equalRankDeterminantDensity F m g : ℝ) : ℂ) * _ = _
    have hweight := rectangularExchangeWeight_mul_density F m d s g
    change (((equalRankDeterminantDensity F m g : ℝ) : ℂ) * δc g) *
      rectangularExchangeWeight F m d s g = _ at hweight
    have hqg : q g = ((equalRankDeterminantDensity F m g : ℝ) : ℂ) * a *
        rectangularExchangeWeight F m d s g * ℓ₁ (π₁ g⁻¹ v₁) *
        L₂.val (π₂ (rectangularExchangeSecondArgument F m d g X) v₂) := by
      dsimp only [q]
      apply (div_eq_iff (hδ g)).2
      unfold W rectangularExchangeMellinKernel
      rw [← hweight]
      ring
    rw [hqg]
    change _ = _ * (ψ.complex (-(((w₀⁻¹).val * rectangularExchangeLower Y g X B) (Fin.last n) 0)) *
      φ ((w₀⁻¹).val * rectangularExchangeLower Y g X B))
    unfold rectangularExchangeSecondArgument
    ring
  change (Integrable H (((μY).prod μM).prod μM) ↔ Integrable _ (((μY).prod μM).prod η)) ∧ _ at hinv
  rw [he] at hinv
  have hH := hinv.1.mpr hprod.1
  let e : Mat × (YMat × Mat) ≃ᵐ (YMat × Mat) × Mat :=
    MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Mat))
  have heP : MeasurePreserving e ((μM).prod ((μY).prod μM)) (((μY).prod μM).prod μM) :=
    ((Measure.measurePreserving_swap (μ := μM) (ν := μY)).prod (MeasurePreserving.id μM)).comp
      (measurePreserving_prodAssoc μM μY μM).symm
  have hJp := heP.integrable_comp_of_integrable hH
  let u : Mat × (YMat × Mat) ≃ᵐ Mat × Front :=
    (MeasurableEquiv.refl Mat).prodCongr exchangeJoinRowsEquiv
  have hu : MeasurePreserving u ((μM).prod ((μY).prod μM)) ((μM).prod μF) :=
    (MeasurePreserving.id μM).prod (measurePreserving_exchangeJoinRowsEquiv ν)
  have heq : S f X ∘ u = H ∘ e := by
    funext z
    change Λ (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRowsEquiv (z.2.1, z.2.2)) *
      U z.1)) = _
    rw [exchangeJoinRowsEquiv_apply]
    rfl
  refine ⟨(hu.integrable_comp_emb u.measurableEmbedding).mp (heq.symm ▸ hJp), ?_⟩
  rw [← hu.integral_comp' (S f X)]
  change (∫ z, (S f X ∘ u) z ∂(μM).prod ((μY).prod μM)) = _
  rw [heq]
  exact (heP.integral_comp' H).trans (hinv.2.trans (hprod.2.trans (by rw [hq, integral_const_mul])))

set_option maxHeartbeats 3500000 in
/-- Scalar testing of an intertwiner is valid for any linear functional
whenever the corresponding scalar integral converges absolutely. -/
theorem rectangularExchange_eval_linear (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂)
    (A : Gt → V) (hA : HasIntertwiningIntegral r bRank ρ μF (E f) A)
    (g : Gt) (l : V →ₗ[ℂ] ℂ)
    (hi : Integrable (fun Z => l (E f (w * intertwiningUnipotent r bRank F.Carrier Z * g))) μF) :
    l (A g) = ∫ Z, l (E f (w * intertwiningUnipotent r bRank F.Carrier Z * g)) ∂μF := by
  let f' : (T).shahidiSourceDomain hr hbRank s π₁ π₂ μF :=
    ⟨f, mem_intertwiningDomain.mpr ⟨A, hA⟩⟩
  let hμ := (T).isModulusScaling_padic hr hbRank μF
  let A' (g : Gt) := pairFlip.symm ((T).shahidiTargetEval hr hbRank s π₁ π₂
    ((T).shahidiIntertwining hr hbRank s π₁ π₂ hμ hπ₁ hπ₂ f') g)
  have hA' : HasIntertwiningIntegral r bRank ρ μF (E f) A' :=
    (T).hasIntegral_shahidiIntertwining hr hbRank s hμ hπ₁ hπ₂ f'
  let D := twoBlocks r bRank hr hbRank
  let := (T).leviTopologicalGroup D
  rw [hA.unique ((T).leviCompactOpenCofinal D) (isSmooth_pairRepresentation hr hbRank hπ₁ hπ₂) hA']
  exact (T).shahidiIntertwining_eval_linear hr hbRank s π₁ π₂ hμ hπ₁ hπ₂ f' g l hi

variable (L₁ : SmoothDual π₁)

local notation "M" => pairFunctional L₁.val L₂.val
local notation "W" => rectangularExchangeScalarSlice F m d π₁ π₂ L₁.val ψ s L₂

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3700 in
/-- Uniform square truncation for the actual weak integral. The second
Whittaker functional may be nonsmooth. -/
theorem exists_rectangularExchange_scalarIntegral_on
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hcusp : GeneralLinear.IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (hW : HasWhittakerCompactScalarCover F n (fun g => L₂.val (π₂ g v₂)))
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : SchwartzBruhat Front)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : Gt → V) (hA : HasIntertwiningIntegral r bRank ρ μF (E f) A)
    (C : Set XMat) (hC : IsCompact C) :
    ∃ B₀ : Set Mat, IsCompact B₀ ∧ ∀ X ∈ C, ∀ B₁ : Set Mat, B₀ ⊆ B₁ →
      (∫ B in B₁, M (A (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B))) ∂μM) =
        (ω₁ (-1) : ℂ) *
        (∫ g, rectangularExchangeMellinKernel F m d π₁ π₂ L₁.val L₂.val v₁ v₂ s g X ∂η) *
        ∫ Z, rectangularExchangePhasedCutoff F m d ψ φ Z ∂μF := by
  obtain ⟨Q, hQ, hcov⟩ := exists_rectangularExchange_compactPivot F m d π₁ hπ₁ hcusp hirr
    L₁ v₁ _ hW C hC
  let B₀ := (fun z : G × XMat × Front => rectangularExchangeTargetSquare F m d z.1 z.2.1 z.2.2) ''
    (Q ×ˢ (C ×ˢ tsupport (φ : Front → ℂ)))
  refine ⟨B₀, (hQ.prod (hC.prod φ.hasCompactSupport)).image
    (continuous_rectangularExchangeTargetSquare F m d), ?_⟩
  intro X hX B₁ hB₁
  obtain ⟨hi, he⟩ := rectangularExchangeScalarSlice_integral F m d π₁ π₂ L₁.val v₁ v₂ ψ ν s L₂
    hπ₁ hπ₂ X f φ hf ω₁ hω (rectangularExchange_integrableMellinKernel F m d π₁ π₂
      hπ₁ hπ₂ hcusp hirr L₁ L₂.val v₁ v₂ hW ν s X)
  rw [← he, integral_prod _ hi]
  have heq : ∀ᵐ B ∂μM, M (A (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B))) =
      ∫ x, W f X (B, x) ∂μF := by
    filter_upwards [hi.prod_right_ae] with B hB
    exact rectangularExchange_eval_linear F m d π₁ π₂ ν s hπ₁ hπ₂ f A hA _ M hB
  refine (integral_congr_ae (ae_restrict_of_ae heq)).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro B hnB
  have hB : B ∉ B₀ := fun h => hnB (hB₁ h)
  let U := w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)
  have hz (x : Front) : M (E f (w * intertwiningUnipotent r bRank F.Carrier x * U)) = 0 := by
    obtain ⟨⟨Y, H⟩, rfl⟩ := (exchangeJoinRowsEquiv (F := F.Carrier) («c» := c) (t := r) («r» := r)).surjective x
    rw [exchangeJoinRowsEquiv_apply]
    by_cases hH : H ∈ Set.range (Units.val : G → Mat)
    · obtain ⟨g, rfl⟩ := hH
      by_contra hn
      change M (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) *
        (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)))) ≠ 0 at hn
      rw [rectangularExchange_scalarIntegrand_whittaker F m d π₁ π₂ s v₁ v₂ ψ L₁.val L₂ f φ
        hf ω₁ hω] at hn
      obtain ⟨hCoeff, hCut⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨hCoeff, h₂⟩ := mul_ne_zero_iff.mp hCoeff
      have hg := hcov X g hX (mul_ne_zero_iff.mp hCoeff).2 h₂
      let Z := rectangularExchangeAffineEquiv F m d g X (Y, B)
      have hZ : Z ∈ tsupport (φ : Front → ℂ) := subset_closure (by
        change φ Z ≠ 0
        simpa only [Z, rectangularExchangeAffineEquiv_apply] using (mul_ne_zero_iff.mp hCut).2)
      exact hB ⟨(g, X, Z), ⟨hg, hX, hZ⟩, rectangularExchangeTargetSquare_affineEquiv F m d g X Y B⟩
    · rw [rectangularExchange_eval_singular F m d π₁ π₂ s v₁ v₂ f φ hf Y H X B hH, map_zero]
  change ∫ x : Front, M (E f (w * intertwiningUnipotent r bRank F.Carrier x * U)) ∂μF = 0
  simp only [hz, integral_zero]

end Langlands.Shahidi
