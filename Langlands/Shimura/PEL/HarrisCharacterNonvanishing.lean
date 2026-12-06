import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Shimura.PEL.HarrisCompactCharacterProjection
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisKottwitzCompactConvolution
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction

/-! # Nonvanishing of Harris characters on left `K_∞`-finite tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Topology
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open scoped BigOperators ContDiff InnerProductSpace TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Kc" => harrisCompactFactor D C
local notation "B" => (ℝ ⊗[ℚ] A)

private theorem harrisCompactFactor_le_normOne : Kc ≤ normOne σ := by
  intro g hg
  have hg' : multiplier σ g = 1 := hg.2
  change multiplier σ g ^ 2 = 1
  rw [hg', one_pow]

private theorem isLeftCompactFinite_extend_convolution [Module.Finite ℚ A]
    [CompactSpace ↥Kc] [MeasurableSpace ↥Kc] [BorelSpace ↥Kc]
    (χ : Subgroup.center G →* ℂˣ) (ν : Measure Kc)
    [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] (a : C(Kc, ℂ))
    (ha : IsFiniteVector leftRegular a) {f : G₁ → ℂ} (hf : Continuous f) :
    IsLeftCompactFinite D C
      (extendFromNormOne σ χ
        (compactLeftConvolution σ ν (Subgroup.inclusion (harrisCompactFactor_le_normOne D C))
          a f)) := by
  let ι := Subgroup.inclusion (harrisCompactFactor_le_normOne D C)
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let L : (G₁ → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := extendFromNormOne σ χ
      map_add' := fun p q => by ext g; simp [extendFromNormOne, mul_add]
      map_smul' := fun c p => by ext g; simp [extendFromNormOne, mul_left_comm] }
  let T := L.comp (compactLeftConvolutionLinear σ ν ι hι f hf)
  let S := orbitSpan leftRegular a
  let : FiniteDimensional ℂ S := ha
  apply Submodule.finiteDimensional_of_le (S₂ := S.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let z : Kc := ⟨(normalized σ k.val).val, normalized_mem_harrisCompactFactor D C k⟩
  have hz : normalized σ k.val = ι z := rfl
  have hnorm (g : G) : normalized σ (k.val⁻¹ * g) = (ι z)⁻¹ * normalized σ g := by
    change ((splitCentreEquiv σ).symm (k.val⁻¹ * g)).2 = _
    rw [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, ← hz]
    rfl
  have heq : Langlands.FunctionAction.functionRepresentation (D.archimedeanCentralizer C) G k
      (extendFromNormOne σ χ (compactLeftConvolution σ ν ι a f)) =
      (χ (scalarCentral σ (scale σ k.val⁻¹)) : ℂ) • T (leftRegular z a) := by
    funext g
    change extendFromNormOne σ χ (compactLeftConvolution σ ν ι a f) (k.val⁻¹ * g) =
      (χ (scalarCentral σ (scale σ k.val⁻¹)) : ℂ) *
        extendFromNormOne σ χ (compactLeftConvolution σ ν ι (leftRegular z a) f) g
    have hscale : scalarCentral σ (scale σ k.val⁻¹ * scale σ g) =
        scalarCentral σ (scale σ k.val⁻¹) * scalarCentral σ (scale σ g) :=
      Subtype.ext (map_mul (scalarPoint σ) _ _)
    simp only [extendFromNormOne, hnorm, compactLeftConvolution_translate, scale_mul, hscale,
      map_mul, Units.val_mul, mul_assoc]
  change Langlands.FunctionAction.functionRepresentation (D.archimedeanCentralizer C) G k
    (extendFromNormOne σ χ (compactLeftConvolution σ ν ι a f)) ∈ S.map T
  rw [heq]
  exact (S.map T).smul_mem _ (Submodule.mem_map_of_mem (action_mem_orbitSpan leftRegular z a))

private theorem continuous_splitCharacter (P : RealRepresentation.{u,v,w,h} D C)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ⁻¹) :
    Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) := by
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : P.Space)
  have hv : ⟪v₀, v₀⟫_ℂ ≠ 0 := fun h => hv₀ (inner_self_eq_zero.mp h)
  have hc : Continuous fun r : ℝˣ => P.action (scalarPoint σ r⁻¹) v₀ :=
    P.continuous_action.comp (((continuous_scalarPoint σ).comp continuous_inv).prodMk
      continuous_const)
  refine (((continuous_const (y := v₀)).inner hc).div_const ⟪v₀, v₀⟫_ℂ).congr fun r => ?_
  have hz : scalarCentral σ r⁻¹ = (scalarCentral σ r)⁻¹ :=
    Subtype.ext (map_inv (scalarPoint σ) r)
  have ha : P.action (scalarPoint σ r⁻¹) v₀ = (χ (scalarCentral σ r) : ℂ) • v₀ := by
    change P.linearAction (scalarCentral σ r⁻¹) v₀ = _
    rw [hχ (scalarCentral σ r⁻¹) v₀]
    simp [hz]
  change ⟪v₀, P.action (scalarPoint σ r⁻¹) v₀⟫_ℂ / ⟪v₀, v₀⟫_ℂ = _
  rw [ha, inner_smul_right, mul_div_cancel_right₀ _ hv]

set_option maxHeartbeats 1200000 in
/-- Every Harris real representation with the inverse central character has a left
compact-finite test function on which its character trace is nonzero. -/
theorem harrisCharacterNonvanishing : HarrisCharacterNonvanishingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hχ
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : CompactSpace Kc := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace Kc := borel Kc
  let : BorelSpace Kc := ⟨rfl⟩
  let ι := Subgroup.inclusion (harrisCompactFactor_le_normOne D C)
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let : SecondCountableTopology Kc :=
    (IsEmbedding.of_comp hι continuous_subtype_val
      (show IsEmbedding (Subtype.val : Kc → G) from IsEmbedding.subtypeVal)).secondCountableTopology
  let ν := Langlands.Analysis.compactProbabilityHaar Kc
  obtain ⟨a, ha, hQ, hQQ, hM⟩ := exists_harrisCompactAverage_projection D C P ν hχ
  let Q := compactAverage ν (continuous_harrisCompactAction D C P) a
  let M := Q.toLinearMap.range
  let : FiniteDimensional ℂ M := hM
  let : CompleteSpace M := FiniteDimensional.complete ℂ M
  let i : M →L[ℂ] P.Space := M.subtypeL
  let q : P.Space →L[ℂ] M := Q.codRestrict M fun x => ⟨x, rfl⟩
  have hqi (x : M) : q (i x) = x := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change Q (x : P.Space) = (x : P.Space)
    change Q y = (x : P.Space) at hy
    rw [← hy]
    exact hQQ y
  let : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr fun h => hQ (by
    apply ContinuousLinearMap.ext
    intro x
    have hx : Q x ∈ M := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at hx
    exact hx)
  let b := stdOrthonormalBasis ℂ M
  let L (g : G₁) : ℂ := ∑ j, ⟪b j, q (P.action g.val (i (b j)))⟫_ℂ
  have haction (x : P.Space) : Continuous fun g : G₁ => P.action g.val x :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hL : Continuous L := continuous_finsetSum _ fun j _ =>
    continuous_const.inner (q.continuous.comp (haction (i (b j))))
  have hL₁ : 0 < (L 1).re := by
    have hb (j : Fin (Module.finrank ℂ M)) : ⟪b j, b j⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp only [L, Subgroup.coe_one, map_one, one_apply_eq_self, hqi, hb,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, Complex.natCast_re]
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := M))
  let U : Set G₁ := {g | 0 < (L g).re}
  have hU : U ∈ 𝓝 (1 : G₁) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hL)).mem_nhds hL₁
  have hB : (1 : B) ≠ 0 := by
    intro h
    exact one_ne_zero (D.injective_algebraMap_real (show algebraMap ℝ B 1 = algebraMap ℝ B 0 by
      simpa only [map_one, map_zero] using h))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hB
  let c := AlgebraInvolution.realLinearCoordinates A
  obtain ⟨φ, hφ, hφpos, hφ₁, hφcomp, hφsupp⟩ :=
    exists_normOne_coordinates_bump σ c ℓ hℓ (1 : G₁) hU
  let ψ (g : G₁) : ℝ := φ (c g.val.realElement)
  let f (g : G₁) : ℂ := (ψ g : ℂ)
  have hψ : Continuous ψ :=
    hφ.continuous.comp ((continuous_realPoint_coordinates σ c).comp continuous_subtype_val)
  have hfcont : Continuous f := Complex.continuous_ofReal.comp hψ
  have hfcomp : HasCompactSupport f := hφcomp.comp_left Complex.ofReal_zero
  let φC := Complex.ofReal ∘ φ
  have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  have hfs : IsSmoothOnNormOne σ f := by
    intro d c' g₀
    let e := AlgebraInvolution.coordinateChange c c'
    refine ⟨univ, φC ∘ e, isOpen_univ, mem_univ _, (hφC.comp e.contDiff).contDiffOn, ?_⟩
    intro g _
    change φC (c g.val.realElement) = φC (e (c' g.val.realElement))
    rw [AlgebraInvolution.coordinateChange_apply]
  have hχcont := continuous_splitCharacter D C P hχ
  let f₀ := TestFunction.ofNormOne σ ℓ hℓ χ hχcont f hfs hfcomp
  let f₁s := compactLeftConvolution σ ν ι a f
  let f₁ := TestFunction.ofNormOne σ ℓ hℓ χ hχcont f₁s
    (isSmoothOnNormOne_compactLeftConvolution σ ν ι hι a c hφC)
    (hasCompactSupport_compactLeftConvolution σ ν ι hι a hfcomp)
  let T₀ := P.integratedTestFunction μ f₀
  let T₁ := P.integratedTestFunction μ f₁
  have hT₀ (x : P.Space) : T₀ x = ∫ g : G₁, f g • P.action g.val x ∂μ := by
    simp only [T₀, RealRepresentation.integratedTestFunction_apply, f₀, TestFunction.ofNormOne_apply]
  have hT₁ : T₁ = i.comp (q.comp T₀) := by
    apply ContinuousLinearMap.ext
    intro x
    change T₁ x = Q (T₀ x)
    simp only [T₁, RealRepresentation.integratedTestFunction_apply, f₁,
      TestFunction.ofNormOne_apply, hT₀]
    let R := P.action.comp (Subgroup.subtype (normOne σ))
    have hR : IsContinuousRepresentation R :=
      P.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact integral_compactLeftConvolution_smul_action σ ν ι R hR hι a hfcont hfcomp μ x
  have htrace := operatorTrace_finite_compression i (q.comp T₀)
  rw [← hT₁] at htrace
  have hdiagIntegral (j : Fin (Module.finrank ℂ M)) :
      ⟪b j, q (T₀ (i (b j)))⟫_ℂ =
      ∫ g : G₁, f g * ⟪b j, q (P.action g.val (i (b j)))⟫_ℂ ∂μ := by
    let x := i (b j)
    let p := (innerSL ℂ (b j)).comp q
    have hI : Integrable (fun g : G₁ => f g • P.action g.val x) μ :=
      (hfcont.smul (haction x)).integrable_of_hasCompactSupport hfcomp.smul_right
    calc
      _ = p (∫ g : G₁, f g • P.action g.val x ∂μ) := by rw [← hT₀]; rfl
      _ = ∫ g : G₁, p (f g • P.action g.val x) ∂μ := (p.integral_comp_comm hI).symm
      _ = _ := by simp [p, x, smul_eq_mul]
  have hTraceValue : operatorTrace T₁ = ∫ g : G₁, f g * L g ∂μ := by
    rw [htrace.2, operatorTrace_eq_sum_diagonal b]
    change (∑ j, ⟪b j, q (T₀ (i (b j)))⟫_ℂ) = _
    simp_rw [hdiagIntegral]
    rw [← integral_finsetSum Finset.univ]
    · simp only [L, Finset.mul_sum]
    · intro j _
      have hcont : Continuous fun g : G₁ => f g * ⟪b j, q (P.action g.val (i (b j)))⟫_ℂ :=
        hfcont.mul (continuous_const.inner (q.continuous.comp (haction (i (b j)))))
      exact hcont.integrable_of_hasCompactSupport hfcomp.mul_right
  have hpos : 0 < (∫ g : G₁, f g * L g ∂μ).re := by
    have hI : Integrable (fun g : G₁ => f g * L g) μ :=
      (hfcont.mul hL).integrable_of_hasCompactSupport hfcomp.mul_right
    change 0 < RCLike.re (∫ g : G₁, f g * L g ∂μ)
    rw [← integral_re hI]
    change 0 < ∫ g : G₁, (f g * L g).re ∂μ
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcont : Continuous fun g : G₁ => ψ g * (L g).re :=
      hψ.mul (Complex.continuous_re.comp hL)
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G₁))
      hφcomp.mul_right ?_ ?_
    · intro g
      by_cases hg : ψ g = 0
      · simp [hg]
      · have hg' : 0 < (L g).re := hφsupp (subset_tsupport ψ hg)
        exact mul_nonneg (hφpos _) hg'.le
    · rw [show ψ 1 = 1 from hφ₁, one_mul]
      exact hL₁.ne'
  refine ⟨f₁, isLeftCompactFinite_extend_convolution D C χ ν a ha hfcont, operatorTrace T₁, ?_, ?_⟩
  · intro hz
    rw [← hTraceValue, hz, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  · exact (hasTrace_iff_integratedTestFunction D C P μ f₁ _).mpr ⟨htrace.1, rfl⟩

end Langlands.Shimura.KottwitzReal
