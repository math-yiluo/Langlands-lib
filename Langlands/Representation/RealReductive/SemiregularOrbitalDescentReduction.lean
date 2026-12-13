import Langlands.Representation.RealReductive.SemiregularOrbitalDescentReductionStatement
import Langlands.Representation.RealReductive.CartanSubgroupRegular

/-! # Construction of the common test on a semiregular slice -/

noncomputable section

set_option autoImplicit false

open Filter Topology Langlands.Shimura.KottwitzReal MeasureTheory
open scoped ContDiff

namespace Langlands.RealReductive

universe u v

local notation "Q₁" => rankOneQuadraticForm (rankOneSignatureSign 1)

private theorem smooth_quadratic : ContDiff ℝ ∞ Q₁ := by
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  unfold rankOneQuadraticForm
  simp only [Complex.normSq_apply]
  fun_prop

private theorem orbitIntegral_pull_quadratic (p : ℝ × ℂ) (d : ℝ → ℂ) (f : ℝ × ℂ → ℂ) :
    rankOneNormalizedOrbitIntegral 1 p (fun z => d (Q₁ z) * f z) =
      d (Q₁ p) * rankOneNormalizedOrbitIntegral 1 p f := by
  unfold rankOneNormalizedOrbitIntegral
  dsimp only
  rw [mul_smul_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (rankOneQuadraticForm_ae_eq _ (Q₁ p)
    (rankOneSignatureSign_sq 1))] with z hz
  rw [hz]

private theorem exists_slice_test {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : E →ₗ[ℝ] A) (j : (ℝ × ℂ) →ₗ[ℝ] A) (hj : Function.Injective j)
    (a : ℂ) {D : E × ℝ → ℂ} (hD : ContDiff ℝ ∞ D) (hcD : HasCompactSupport D)
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hcF : HasCompactSupport F) :
    ∃ φ : E × (ℝ × ℂ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ Y p, rankOneNormalizedOrbitIntegral 1 p (fun z => φ (Y, z)) =
        a * D (Y, Q₁ p) * rankOneNormalizedOrbitIntegral 1 p (fun z => F (K Y + j z)) := by
  let φ : E × (ℝ × ℂ) → ℂ := fun x => a * D (x.1, Q₁ x.2) * F (K x.1 + j x.2)
  refine ⟨φ, ?_, ?_, fun Y p => orbitIntegral_pull_quadratic p (fun t => a * D (Y, t)) _⟩
  · exact (contDiff_const.mul (hD.comp (contDiff_fst.prodMk
      (smooth_quadratic.comp contDiff_snd)))).mul (hF.comp
        ((K.toContinuousLinearMap.contDiff.comp contDiff_fst).add
          (j.toContinuousLinearMap.contDiff.comp contDiff_snd)))
  · let L : E × (ℝ × ℂ) →ₗ[ℝ] E × A :=
      (LinearMap.fst ℝ E (ℝ × ℂ)).prod (K.coprod j)
    have hinj : Function.Injective L := by
      rintro ⟨Y,z⟩ ⟨Y',z'⟩ he
      change (Y, K Y + j z) = (Y', K Y' + j z') at he
      obtain ⟨rfl, h⟩ := Prod.mk.inj he
      exact Prod.ext rfl (hj (add_left_cancel h))
    have hL := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    have hC : IsCompact (Prod.fst '' tsupport D) := IsCompact.image hcD continuous_fst
    apply HasCompactSupport.of_support_subset_isCompact (hL.isCompact_preimage
      (hC.prod (show IsCompact (tsupport F) from hcF)))
    intro x hx
    have hd : D (x.1, Q₁ x.2) ≠ 0 := fun h => hx (by simp [φ, h])
    have hf : F (K x.1 + j x.2) ≠ 0 := fun h => hx (by simp [φ, h])
    exact ⟨⟨_, subset_tsupport D hd, rfl⟩, subset_tsupport F hf⟩

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open RealReductiveGroup

private theorem quadratic_elliptic (t : ℝ) : Q₁ (t, 0) = t ^ 2 := by
  simp [rankOneQuadraticForm]

private theorem quadratic_split (t : ℝ) : Q₁ (0, (|t| : ℝ)) = -(t ^ 2) := by
  simp [rankOneQuadraticForm, rankOneSignatureSign, Complex.normSq_ofReal, ← sq]

private theorem elliptic_scalar (a w D I : ℂ) :
    w * D * (a * I) = w * (a * D * I) := by ring

private theorem split_scalar (a b a' w D I : ℂ) (hb : b ≠ 0) (ha' : a' ≠ 0) :
    a / (b * a') * (b * w * D * (a' * I)) = w * (a * D * I) := by
  field_simp

set_option maxHeartbeats 1600000 in
/-- Construct the simultaneous test from centralizer descent, the orbit measures
and the common factor in the signed denominators. -/
theorem semiregularOrbitalDescentReduction : SemiregularOrbitalDescentReductionStatement.{u,v} := by
  intro desc model denom A _ _ _ _ _ G _ _ _ R hR h hh α hα T U V hT hUV hbr h' V' κ he hV' hκ hh'
    P hP x hx hxreg P' hP' x' hs hx' d μ _ μH _ _ ν μH' _ _ ν' hν hν'
  let s : R.zeroGroup := x.val.1
  have hs' : s ∈ R.cartanSubgroup h' := by
    unfold s
    rw [← hs]
    exact x'.val.1.property
  obtain ⟨η, η', hη, hη', transfer⟩ :=
    desc A G R hR h h' hh hh' s x.val.1.property hs' μ μH ν μH' ν' hν hν'
  obtain ⟨a, a', j, ha, ha', hj, horb⟩ :=
    model A G R hR h hh α hα T U V hT hUV hbr h' V' κ he hV' hκ hh' P hP x hx hxreg η η' hη hη'
  obtain ⟨b, D, hb, hD, hcD, _, hd⟩ :=
    denom A G R hR h hh α hα T U V hT hUV hbr h' V' κ he hV' hκ hh' P hP x hx hxreg P' hP' x' hs hx'
  refine ⟨a / (b * a'), div_ne_zero ha (mul_ne_zero hb ha'), ?_⟩
  intro f hf hcf
  obtain ⟨F, hF, hcF, h₁, h₂⟩ := transfer f hf.1 hcf
  let r := Complex.imLm.comp (α.comp (R.cartanZeroToCartan h))
  let K : R.cartanZeroLieAlgebra h →ₗ[ℝ] R.cartanZeroLieAlgebra h :=
    LinearMap.id - r.smulRight T
  obtain ⟨φ, hφ, hcφ, hI⟩ := exists_slice_test
    ((R.cartanZeroLieAlgebra h).subtype.comp K) j hj a hD hcD hF hcF
  refine ⟨φ, hφ, hcφ, ?_⟩
  have t₁ : Tendsto (fun p : R.cartanZeroLieAlgebra h × ℝ => K p.1 + p.2 • T)
      (𝓝 0) (𝓝 0) := by
    have hc := K.continuous_of_finiteDimensional
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂ : Tendsto (fun p : R.cartanZeroLieAlgebra h × ℝ => κ p.1 + p.2 • V')
      (𝓝 0) (𝓝 0) := by
    have hc := κ.continuous_of_finiteDimensional
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hd, t₁.eventually h₁, t₂.eventually h₂] with p hp hp₁ hp₂
  intro ht
  obtain ⟨hy, hy', he₁, he₂⟩ := hp ht
  obtain ⟨hm₁, hm₂⟩ := horb F hF.continuous hcF p.1 p.2 ht
  have hreg := isRegular_of_mem_rhoCoverRegularSet hR hh hP
    (fun _ => R.finrank_cartanRootSpace_eq_one hh) hy
  have hreg' := isRegular_of_mem_rhoCoverRegularSet hR hh' hP'
    (fun _ => R.finrank_cartanRootSpace_eq_one hh') hy'
  change R.IsRegular (((x'.val.1 : R.zeroGroup) * R.cartanZeroExp h' (κ p.1 + p.2 • V') : R.zeroGroup) : G) at hreg'
  rw [hs] at hreg'
  have H := (hp₁ hreg).trans hm₁
  have H' := (hp₂ hreg').trans hm₂
  refine ⟨hy, hy', ?_, ?_⟩
  · unfold invariantIntegral
    rw [he₁, hI, quadratic_elliptic, Complex.real_smul]
    change (p.2 : ℂ) * D (p.1, p.2 ^ 2) * cartanOrbitalIntegral h ν
      (s * R.cartanZeroExp h (K p.1 + p.2 • T)) f = _
    rw [H]
    exact elliptic_scalar _ _ _ _
  · unfold invariantIntegral
    rw [he₂, hI, quadratic_split, Complex.real_smul]
    change _ * (_ * cartanOrbitalIntegral h' ν'
      ((x'.val.1 : R.zeroGroup) * R.cartanZeroExp h' (κ p.1 + p.2 • V')) f) = _
    rw [hs, H']
    exact split_scalar _ _ _ _ _ _ hb ha'

end Langlands.RealReductive
