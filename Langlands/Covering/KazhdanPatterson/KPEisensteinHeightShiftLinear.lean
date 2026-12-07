import Langlands.Analysis.FactorialWeightedSeries
import Langlands.Covering.KazhdanPatterson.KPEisensteinHeightShiftSections

/-!
# A bounded family of height-shift multipliers

The change of logarithmic Iwasawa height under a fixed right translation is bounded
because it is invariant on the left under the Borel and continuous on the standard
maximal compact subgroup. A factorial-weighted series in this change gives a linear
family of multipliers of inducing sections, with a bound in the `ℓ¹` norm.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open Filter NumberField
open scoped Nat NNReal

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The change of logarithmic Iwasawa height in direction `d` under right multiplication by
`a`. -/
def iwasawaHeightShift (d : Fin r → ℝ) (a g : AdelicGL K r) : ℝ :=
  ∑ j, d j *
    (Real.log (((iwasawaNorm K r j (g * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
      Real.log (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ))

/-- A fixed right translation has bounded change of logarithmic Iwasawa height. -/
theorem exists_norm_iwasawaHeightShift_le (d : Fin r → ℝ) (a : AdelicGL K r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g, ‖iwasawaHeightShift d a g‖ ≤ R := by
  have hχ : Continuous (fun v : Fin r → ℝ => ((∑ j, d j * v j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hc : Continuous (fun g => (iwasawaHeightShift d a g : ℂ)) :=
    continuous_iwasawaHeightShiftProfile (p := MonoidHom.id (AdelicGL K r)) continuous_id hχ a
  obtain ⟨R, hR⟩ := ((isCompact_standardCompact K r).image hc.norm).bddAbove
  refine ⟨max 0 R, le_max_left _ _, fun g => ?_⟩
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization K r g
  have hshift : iwasawaHeightShift d a g = iwasawaHeightShift d a k := by
    rw [hg, iwasawaHeightShift, iwasawaHeightShift]
    exact Finset.sum_congr rfl fun j _ => congrArg (d j * ·) (iwasawaHeightShift_mul_left a hb k j)
  rw [hshift, ← Complex.norm_real]
  exact (hR ⟨k, hk, rfl⟩).trans (le_max_right _ _)

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.HolomorphicFamily Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- For a fixed section `f`, the factorial-weighted height-shift multipliers form a linear
family of inducing sections whose values are bounded by `C ‖q‖ ‖f(x)‖`. -/
theorem exists_kpEisensteinHeightShiftLinear
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (d : Fin r → ℝ) (a : AdelicGL K r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : lp (fun _ : ℕ => ℂ) 1 →ₗ[ℂ] (D.cocycle.Extension → ℂ),
      (∀ q, s q ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) ∧
      (∀ q x, ‖s q x‖ ≤ C * ‖q‖ * ‖f x‖) ∧
      ∀ q x, s q x = (∑' k,
        (iwasawaHeightShift d a (kpNumberFieldAdelicProjection D x) : ℂ) ^ k *
          ((((Real.sqrt (k ! : ℝ))⁻¹ : ℝ) : ℂ) * q k)) * f x := by
  let t (x : D.cocycle.Extension) : ℂ := iwasawaHeightShift d a (kpNumberFieldAdelicProjection D x)
  let w (k : ℕ) : ℂ := ((Real.sqrt (k ! : ℝ))⁻¹ : ℝ)
  let F (q : lp (fun _ : ℕ => ℂ) 1) (x : D.cocycle.Extension) : ℂ :=
    (∑' k, t x ^ k * (w k * q k)) * f x
  let s : lp (fun _ : ℕ => ℂ) 1 →ₗ[ℂ] (D.cocycle.Extension → ℂ) :=
    { toFun := F
      map_add' := by
        intro q q'
        funext x
        change F (q + q') x = F q x + F q' x
        simp only [F, lp.coeFn_add, Pi.add_apply, mul_add]
        rw [(summable_factorialWeighted q (t x)).tsum_add
          (summable_factorialWeighted q' (t x)), add_mul]
      map_smul' := by
        intro b q
        funext x
        change F (b • q) x = b * F q x
        have heq : (fun k => t x ^ k * (w k * (b • q) k)) =
            fun k => b * (t x ^ k * (w k * q k)) := by
          funext k
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [F, heq, tsum_mul_left, mul_assoc] }
  obtain ⟨R, _, hR⟩ := exists_norm_iwasawaHeightShift_le d a
  refine ⟨Real.sqrt (Real.exp (R ^ 2)), Real.sqrt_nonneg _, s, ?_, ?_, fun q x => rfl⟩
  · intro q
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin r → ℝ => ∑ j, d j * v j) :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) j)
    exact iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf
      ((contDiff_factorialWeighted q).comp hd) a
  · intro q x
    change ‖F q x‖ ≤ _
    dsimp only [F]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply norm_tsum_factorialWeighted_le q
    rw [show t x = (iwasawaHeightShift d a (kpNumberFieldAdelicProjection D x) : ℂ) from rfl,
      Complex.norm_real]
    exact hR _

end Langlands.KazhdanPatterson
