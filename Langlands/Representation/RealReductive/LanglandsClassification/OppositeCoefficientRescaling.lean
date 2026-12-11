import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Rescaling scalar induced coefficients on the opposite cell -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
  _root_.Topology
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "N" => P.coverNbar (MonoidHom.id G)
local notation "S" => P.inducingSubgroup
local notation "Q" => G ⧸ S
local notation "mk" => (QuotientGroup.mk : G → Q)
local notation "A" => P.inductionSplitCoord

private theorem inner_inducingRep (hσ : σ.IsUnitary) (s : S) (x y : σ.Space) :
    ⟪P.inducingRep σ ν s x, P.inducingRep σ ν s y⟫_ℂ =
      Real.exp (2 * ((ν (P.splitCoord (P.inducingLevi s))).re +
        P.rho (P.splitCoord (P.inducingLevi s)))) • ⟪x, y⟫_ℂ := by
  let z := ν (P.splitCoord (P.inducingLevi s)) + (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)
  simp only [P.inducingRep_apply, smul_apply, inner_smul_left,
    inner_smul_right, Complex.real_smul]
  rw [hσ (P.zeroLeviPart (P.inducingLevi s)) x y]
  change Complex.exp z * (conj (Complex.exp z) * ⟪x, y⟫_ℂ) =
    (Real.exp (2 * z.re) : ℂ) * ⟪x, y⟫_ℂ
  rw [← mul_assoc, mul_comm (Complex.exp z) (conj (Complex.exp z)),
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.norm_exp,
    ← Real.exp_nat_mul, Nat.cast_ofNat]

private theorem inner_embed_translation (F₁ F₂ : P.normalizedInductionSmooth σ ν) (g : G) :
    ⟪P.normalizedInductionEmbed σ ν F₂,
      (P.normalizedInduction σ ν).action g (P.normalizedInductionEmbed σ ν F₁)⟫_ℂ =
      ∫ k : R.maximalCompact, ⟪F₂.val k, F₁.val (g⁻¹ * (k : G))⟫_ℂ ∂R.maximalCompactHaar := by
  rw [P.normalizedInduction_action_embed]
  let F := P.normalizedInductionTranslation σ ν g F₁
  change ⟪(P.normalizedInductionEmbed σ ν F₂ : Lp σ.Space 2 R.maximalCompactHaar),
    (P.normalizedInductionEmbed σ ν F : Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ = _
  rw [P.coe_normalizedInductionEmbed, P.coe_normalizedInductionEmbed, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionRestrict σ ν F₂,
    P.coeFn_normalizedInductionRestrict σ ν F] with k hk₂ hk₁
  rw [hk₂, hk₁]
  rfl

private theorem apply_mul_splitPartExp (F : P.normalizedInductionSmooth σ ν) (x : G)
    (H : P.splitPart) :
    F.val (x * (P.splitPartExp H : G)) = Complex.exp (-(ν H + (P.rho H : ℂ))) • F.val x := by
  simpa only [P.coverA_id, P.coe_splitPartExp, OneMemClass.coe_one, mul_one, inv_one, map_one,
    one_apply_eq_self] using F.property.2 x 1 H 1

section OppositeMeasure

variable [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)]
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))] [BorelSpace (P.coverNbar (MonoidHom.id G))]

private theorem inner_embed_translation_opposite (hR : R.IsInnerType) (hσ : σ.IsUnitary)
    (F₁ F₂ : P.normalizedInductionSmooth σ ν) (g : G) :
    ⟪P.normalizedInductionEmbed σ ν F₂,
      (P.normalizedInduction σ ν).action g (P.normalizedInductionEmbed σ ν F₁)⟫_ℂ =
      ∫ n : N, Real.exp (2 * (ν (A (n : G))).re) •
        ⟪F₂.val n, F₁.val (g⁻¹ * (n : G))⟫_ℂ ∂P.oppositeHaar := by
  let F : N → ℂ := fun n => Real.exp (2 * ((ν (A (n : G))).re + P.rho (A (n : G)))) •
    ⟪F₂.val n, F₁.val (g⁻¹ * (n : G))⟫_ℂ
  have hA := P.continuous_inductionSplitCoord.comp (continuous_subtype_val : Continuous ((↑) : N → G))
  have hν : Continuous (fun X : P.splitPart => (ν X).re) :=
    Complex.continuous_re.comp (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hρ := P.rho.continuous_of_finiteDimensional
  have hF : Measurable F := by
    apply Continuous.measurable
    apply (continuous_const.mul ((hν.comp hA).add (hρ.comp hA))).rexp.smul
    exact ((continuous_of_mem_normalizedInductionSmooth F₂.property).comp continuous_subtype_val).inner
      ((continuous_of_mem_normalizedInductionSmooth F₁.property).comp
        (continuous_const.mul continuous_subtype_val))
  rw [P.inner_embed_translation σ ν]
  calc
    _ = ∫ k : R.maximalCompact, Function.extend P.oppositeCellMap F 0 (mk (k : G))
        ∂R.maximalCompactHaar := by
      apply integral_congr_ae
      filter_upwards [P.ae_compact_mem_range_oppositeCellMap hR] with k hk
      obtain ⟨n, hn⟩ := hk
      let b : S := ⟨(n : G)⁻¹ * (k : G), QuotientGroup.eq.mp hn⟩
      have hnb : (n : G) * b = (k : G) := mul_inv_cancel_left _ _
      let r : S := b⁻¹
      have hkr : (k : G) * r = (n : G) := by
        change (k : G) * (↑(b⁻¹) : G) = _
        rw [← hnb, Subgroup.coe_inv, mul_inv_cancel_right]
      have hA' : A (n : G) = P.splitCoord (P.inducingLevi r) := by
        rw [← hkr, P.inductionSplitCoord_compact_mul_inducing]
      have hkn : (k : G) = (n : G) * (↑(r⁻¹) : G) := by
        simpa only [r, inv_inv] using hnb.symm
      have h₂ : F₂.val (k : G) = P.inducingRep σ ν r (F₂.val n) := by
        rw [hkn, P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F₂.property, inv_inv]
      have h₁ : F₁.val (g⁻¹ * (k : G)) = P.inducingRep σ ν r (F₁.val (g⁻¹ * (n : G))) := by
        rw [hkn, ← mul_assoc, P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F₁.property,
          inv_inv]
      rw [← hn, P.injective_oppositeCellMap.extend_apply, h₂, h₁, P.inner_inducingRep σ ν hσ]
      dsimp only [F]
      rw [hA']
    _ = ∫ n : N, P.oppositeCompactWeight (n : G) • F n ∂P.oppositeHaar :=
      P.integral_extend_oppositeCell hR hF
    _ = _ := by
      congr 1
      funext n
      dsimp only [F, oppositeCompactWeight]
      rw [smul_smul, ← Real.exp_add]
      congr 2
      ring

end OppositeMeasure

/-- The scalar integrand after substituting the opposite dilation in an induced coefficient. -/
def rescaledOppositeCoefficient (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : N) : ℂ :=
  let y : G := P.oppositeSplitConj X n
  Real.exp (2 * (ν (A y)).re) • ⟪F₂.val y, F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ

private theorem continuous_rescaledOppositeCoefficient (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (m : P.zeroLeviSubgroup) (X : P.splitPart) :
    Continuous (P.rescaledOppositeCoefficient σ ν F₁ F₂ m X) := by
  have hc : Continuous (fun n : N => (P.oppositeSplitConj X n : G)) :=
    continuous_subtype_val.comp (P.oppositeSplitConj X).continuous
  have hν : Continuous (fun X : P.splitPart => (ν X).re) :=
    Complex.continuous_re.comp (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  apply (continuous_const.mul (hν.comp (P.continuous_inductionSplitCoord.comp hc))).rexp.smul
  exact ((continuous_of_mem_normalizedInductionSmooth F₂.property).comp hc).inner
    ((continuous_of_mem_normalizedInductionSmooth F₁.property).comp
      (continuous_const.mul continuous_subtype_val))

theorem tendsto_rescaledOppositeCoefficient (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (m : P.zeroLeviSubgroup) (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H) (n : N) :
    Tendsto (fun t : ℝ => P.rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H) n)
      atTop (𝓝 ⟪F₂.val 1, F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ) := by
  let f (g : G) : ℂ :=
    Real.exp (2 * (ν (A g)).re) • ⟪F₂.val g, F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ
  have hν : Continuous (fun X : P.splitPart => (ν X).re) :=
    Complex.continuous_re.comp (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hf : Continuous f :=
    (continuous_const.mul (hν.comp P.continuous_inductionSplitCoord)).rexp.smul
      ((continuous_of_mem_normalizedInductionSmooth F₂.property).inner continuous_const)
  have h := (hf.continuousAt (x := 1)).tendsto.comp (P.tendsto_oppositeSplitConj H hH n)
  simpa only [f, rescaledOppositeCoefficient, Function.comp_def, P.inductionSplitCoord_one,
    map_zero, Complex.zero_re, mul_zero, Real.exp_zero, one_smul] using h

section OppositeMeasure

variable [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)]
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))] [BorelSpace (P.coverNbar (MonoidHom.id G))]

theorem rescale_induced_coefficient (hR : R.IsInnerType) (hσ : σ.IsUnitary)
    (F₁ F₂ : P.normalizedInductionSmooth σ ν) (m : P.zeroLeviSubgroup) (X : P.splitPart) :
    Complex.exp ((P.rho X : ℂ) - ν X) *
      ⟪P.normalizedInductionEmbed σ ν F₂,
        (P.normalizedInduction σ ν).action ((P.splitPartExp X : G) * (m : G))
          (P.normalizedInductionEmbed σ ν F₁)⟫_ℂ =
      ∫ n : N, P.rescaledOppositeCoefficient σ ν F₁ F₂ m X n ∂P.oppositeHaar := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : P.oppositeHaar.IsHaarMeasure := P.isHaarMeasure_oppositeHaar hR
  let a : G := P.splitPartExp X
  let g : G := a * (m : G)
  rw [P.inner_embed_translation_opposite σ ν hR hσ F₁ F₂ g]
  rw [P.integral_oppositeSplitConj P.oppositeHaar X]
  have hF₁ (n : N) : F₁.val (g⁻¹ * (P.oppositeSplitConj X n : G)) =
      Complex.exp (ν X + (P.rho X : ℂ)) • F₁.val ((m : G)⁻¹ * (n : G)) := by
    have he : g⁻¹ * (P.oppositeSplitConj X n : G) =
        ((m : G)⁻¹ * (n : G)) * (P.splitPartExp (-X) : G) := by
      simp only [g, a, P.coe_oppositeSplitConj, P.splitPartExp_neg, Subgroup.coe_inv]
      group
    rw [he, P.apply_mul_splitPartExp σ ν, map_neg, map_neg, Complex.ofReal_neg, ← neg_add, neg_neg]
  have hcancel : (Complex.exp ((P.rho X : ℂ) - ν X) *
      (Real.exp (-2 * P.rho X) : ℂ)) * Complex.exp (ν X + (P.rho X : ℂ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [Complex.real_smul, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with n
  simp only [hF₁, inner_smul_right, rescaledOppositeCoefficient, Complex.real_smul]
  calc
    _ = ((Complex.exp ((P.rho X : ℂ) - ν X) *
        (Real.exp (-2 * P.rho X) : ℂ)) * Complex.exp (ν X + (P.rho X : ℂ))) *
        ((Real.exp (2 * (ν (A (P.oppositeSplitConj X n : G))).re) : ℂ) *
          ⟪F₂.val (P.oppositeSplitConj X n : G), F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ) := by
      ac_rfl
    _ = _ := by rw [hcancel, one_mul]

omit [BorelSpace (G ⧸ P.inducingSubgroup)] in
theorem tendsto_rescaled_integral_of_dominated (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (m : P.zeroLeviSubgroup) (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
    (bound : N → ℝ) (hbound : Integrable bound P.oppositeHaar)
    (hdom : ∃ T : ℝ, ∀ᵐ n ∂P.oppositeHaar, ∀ t ≥ T,
      ‖P.rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H) n‖ ≤ bound n) :
    let c (n : N) := ⟪F₂.val 1, F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ
    Integrable c P.oppositeHaar ∧
      Tendsto (fun t : ℝ =>
        ∫ n : N, P.rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H) n ∂P.oppositeHaar)
        atTop (𝓝 (∫ n : N, c n ∂P.oppositeHaar)) := by
  intro c
  obtain ⟨T, hT⟩ := hdom
  have hc : Continuous c := continuous_const.inner
    ((continuous_of_mem_normalizedInductionSmooth F₁.property).comp
      (continuous_const.mul continuous_subtype_val))
  have hlim n := P.tendsto_rescaledOppositeCoefficient σ ν F₁ F₂ m H hH n
  refine ⟨hbound.mono' hc.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [hT] with n hn
    exact le_of_tendsto (hlim n).norm ((eventually_ge_atTop T).mono fun t ht => hn t ht)
  · apply tendsto_integral_filter_of_dominated_convergence bound _ _ hbound
      (Eventually.of_forall hlim)
    · exact Eventually.of_forall fun t =>
        (P.continuous_rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop T] with t ht
      exact hT.mono fun n hn => hn t ht

end OppositeMeasure

end Langlands.RealReductive.ParabolicPair
