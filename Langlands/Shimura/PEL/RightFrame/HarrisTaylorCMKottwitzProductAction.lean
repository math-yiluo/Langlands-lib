import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzProductHaar
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientExpansion
import Langlands.TraceFormula.ProductHaarIntegratedAction

/-! # The real integral and finite Hecke sum on the Harris quotient -/

noncomputable section

set_option autoImplicit false

open MeasureTheory NumberField Set Topology
open Langlands.Analysis Langlands.Analysis.DixmierMalliavin
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported NNReal Pointwise

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gf" => σ.FiniteAdelicPoints

/-- The finite Hecke sum in product coordinates, including the character
of the positive real scale moved to the finite factor. -/
noncomputable def finiteScaleTwistedHeckeSum
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : Gf →* (V →L[ℂ] V)) (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    {J : Subgroup Gf} {R : Type*} [CommRing R] (emb : R →+* ℂ) (w : Gf ⧸ J →₀ R) :
    V →L[ℂ] V :=
  w.sum fun q c => ((finiteScaleCharacter σ χ q.out : ℂ) * emb c) • π q.out

omit [Module.Finite ℚ A] in
theorem finiteScaleTwistedHeckeSum_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : Gf →* (V →L[ℂ] V)) (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    {J : Subgroup Gf} {R : Type*} [CommRing R] (emb : R →+* ℂ) (w : Gf ⧸ J →₀ R)
    (x : V) :
    finiteScaleTwistedHeckeSum σ π χ emb w x =
      w.sum (fun q c => ((finiteScaleCharacter σ χ q.out : ℂ) * emb c) • π q.out x) := by
  simp only [finiteScaleTwistedHeckeSum, Finsupp.sum, sum_apply, smul_apply]

set_option maxHeartbeats 600000 in
/-- On a level-fixed vector, the finite test integrates to the twisted sum
over the left cosets `gJ` in `Gf ⧸ J`, with the exact coefficients of the test. -/
theorem integral_compactFiniteTest_apply_fixed [MeasurableSpace Gf] [BorelSpace Gf]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (π : Gf →* (V →L[ℂ] V)) (hπ : ∀ x, Continuous fun g => π g x)
    (μf : Measure Gf) [μf.IsHaarMeasure] {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (J : Subgroup Gf) (hJo : IsOpen (J : Set Gf)) (hJc : IsCompact (J : Set Gf))
    (hvol : μf (J : Set Gf) = 1) {R : Type*} [CommRing R] (emb : R →+* ℂ)
    (w : Gf ⧸ J →₀ R) (x : V) (hx : ∀ k ∈ J, π k x = x) :
    (∫ g, compactFiniteTest σ χ J emb hJo hJc w g • π g x ∂μf) =
      finiteScaleTwistedHeckeSum σ π χ emb w x := by
  rw [finiteScaleTwistedHeckeSum_apply]
  let c (q : Gf ⧸ J) := (finiteScaleCharacter σ χ q.out : ℂ) * emb (w q)
  let F (q : Gf ⧸ J) (g : Gf) := (c q * cosetIndicator J q.out g) • π g x
  have hF (q : Gf ⧸ J) : Integrable (F q) μf :=
    ((continuous_const.mul (continuous_cosetIndicator J hJo q.out)).smul (hπ x)).integrable_of_hasCompactSupport
        ((hasCompactSupport_cosetIndicator J hJc q.out).mul_left.smul_right)
  have hsum (g : Gf) : compactFiniteTest σ χ J emb hJo hJc w g • π g x =
      ∑ q ∈ w.support, F q g := by
    change (w.support.sum (fun q : Gf ⧸ J => (fun _ : Gf => c q) * cosetIndicator J q.out) g) •
      π g x = _
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.sum_smul, F]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun q _ => hF q)]
  apply Finset.sum_congr rfl
  intro q _
  have hcoset : F q = (q.out • (J : Set Gf)).indicator (fun _ => c q • π q.out x) := by
    funext g
    by_cases h : g ∈ q.out • (J : Set Gf)
    · have hJ : q.out⁻¹ * g ∈ J := (mem_leftCoset_iff q.out).mp h
      have hact : π g x = π q.out x := by
        calc
          π g x = π (q.out * (q.out⁻¹ * g)) x := by rw [mul_inv_cancel_left]
          _ = π q.out x := by rw [map_mul, mul_apply_eq_comp, hx _ hJ]
      simp only [F, cosetIndicator, indicator_of_mem h, Pi.one_apply, mul_one, hact]
    · simp only [F, cosetIndicator, indicator_of_notMem h, mul_zero, zero_smul]
  rw [hcoset, integral_indicator_const _ (isClopen_coset J hJo q.out).1.measurableSet,
    measureReal_def, measure_smul, hvol, ENNReal.toReal_one, one_smul]

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "G₁" => normOne D.rationalInvolution
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option hygiene false in
local notation "H" => QuotientPoints D.rationalInvolution
set_option hygiene false in
local notation "Λ" => rationalSubgroup D.rationalInvolution

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [DiscreteTopology Λ]

set_option maxHeartbeats 950000 in
/-- On vectors fixed by the finite level, apply the twisted finite Hecke sum
and then integrate the real test against the right regular action of `G₁`. -/
theorem quotientIntegratedAction_apply_fixed
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    {R : Type*} [CommRing R] (emb : R →+* ℂ) (J : Subgroup Gf)
    (hJo : IsOpen (J : Set Gf)) (hJc : IsCompact (J : Set Gf)) (w : Gf ⧸ J →₀ R)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant] (hμ : IsProductHaar σ μ₁ J μH)
    (ν : Measure (LeftQuotient Λ)) (hν : IsCompatible Λ μH Measure.count ν) :
    let π := quotientRightRegular Λ ν hν.right_invariant
    ∀ x : Lp ℂ 2 ν, (∀ k ∈ J, π ((1, k) : H) x = x) →
      quotientIntegratedAction σ μH ν hν (compactQuotientTest σ χ J emb hJo hJc fInf w) x =
        ∫ a : G₁, fInf.toFun a.val • π ((a, 1) : H)
          (finiteScaleTwistedHeckeSum σ (π.comp (MonoidHom.inr G₁ Gf)) χ emb w x) ∂μ₁ := by
  intro π x hx
  let : T2Space (LeftQuotient Λ) :=
    leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let ef := D.finiteAdelicPointsContinuousEquiv.toHomeomorph
  let : SecondCountableTopology Gf := ef.symm.secondCountableTopology
  obtain ⟨μf, hHaar, _, _, hvol, hPres⟩ := D.kottwitzFiniteHaar J hJo hμ
  let := hHaar
  let e : G₁ × Gf ≃ₜ* H := ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  have he : Measure.map e (μ₁.prod μf) = μH := hPres.map_eq
  have hscale : productHaarScale e μ₁ μf μH = 1 := by
    unfold productHaarScale
    have hfact (m : Measure H) [m.IsHaarMeasure] (hm : m = μH) :
        Measure.haarScalarFactor m μH = 1 := by
      subst m
      exact Measure.haarScalarFactor_self μH
    let : (Measure.map e (μ₁.prod μf)).IsHaarMeasure := e.isHaarMeasure_map _
    exact hfact _ he
  let F := compactQuotientTest σ χ J emb hJo hJc fInf w
  let b := compactFiniteTest σ χ J emb hJo hJc w
  let πf : Gf →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
    π.comp (MonoidHom.inr G₁ Gf)
  have hπ (y : Lp ℂ 2 ν) : Continuous fun g : H => π g y :=
    continuous_quotientRightRegular_apply Λ ν hν.right_invariant y
  have hπf (y : Lp ℂ 2 ν) : Continuous fun g : Gf => πf g y :=
    (hπ y).comp (continuous_const.prodMk continuous_id)
  have hsplit := productHaarScale_smul_integral e μ₁ μf μH π hπ
    (norm_quotientRightRegular_apply Λ ν hν.right_invariant)
    F (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)
    (fun a : G₁ => fInf.toFun a.val) b
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) (fun _ _ => rfl) x
  have hsplit' := (one_smul ℝ≥0 (∫ g, F g • π g x ∂μH)).symm.trans (hscale ▸ hsplit)
  have hfinite :=
    integral_compactFiniteTest_apply_fixed σ πf hπf μf (χ := χ) J hJo hJc hvol emb w x hx
  change (∫ g, F g • π g x ∂μH) = _
  rw [hsplit']
  exact congrArg (fun y : Lp ℂ 2 ν => ∫ a : G₁, fInf.toFun a.val • π ((a, 1) : H) y ∂μ₁)
    hfinite

end Langlands.Shimura.CentralSimpleUnitaryData
