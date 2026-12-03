import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof
import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Global.AdelicNormOneSiegelDerivativeDecay
import Langlands.Global.AdelicNormOneSiegelPairing

/-! # Mixed enveloping pairings on the norm-one rational quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  InfiniteAdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "slice" => normOnePairingSlice (1 : A)
local notation "μ" => normOneRationalQuotientHaarMeasure F G

/-- The product of any enveloping derivative of a function rapidly decreasing with all
its derivatives on norm-one Siegel sets and the conjugate of any enveloping derivative
of a logarithmically square-integrable automorphic test is integrable. -/
def NormOneMixedPairingIntegrabilityStatement : Prop :=
  ∀ (fam : StandardParabolicFamily F G) (K : Subgroup A),
    IsIwasawaCompact (fam.p fam.bot) K → ∀ {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → ∀ f g : S,
    (∀ w : List (smoothModel F d), HasNormOneSiegelRapidDecay rho
      (adelicIteratedDirectionalValue hsmooth w (evaluate F G f.val))) →
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc (evaluate F G g.val) →
    let act := adelicEnvelopingAction F G hsmooth hcalc
    ∀ u v : AdelicEnvelopingAlgebra F G hsmooth,
      Integrable (fun q => slice (act u f) q * star (slice (act v g) q)) μ

set_option maxHeartbeats 2600000 in
theorem normOneMixedPairingIntegrability : NormOneMixedPairingIntegrabilityStatement (F := F) (G := G) := by
  intro fam K hK N d rho hsmooth hcalc hmax hrho f g hRapid hTest act u v
  let word := adelicDirectionalWordEnveloping hsmooth
  have hWord (w v : List (smoothModel F d)) :
      Integrable (fun q => slice (act (word w) f) q * star (slice (act (word v) g) q)) μ := by
    let f₀ (_ : ℝ) := act (word w) f
    let g₀ := act (word v) g
    refine (normOneSiegelPairing fam.connectedReductive rho hrho f₀ g₀
      (fun y => (continuous_const : Continuous (fun _ : ℝ => evaluate F G (f₀ 0).val y))) ?_).1 0
    intro C₀ hC₀ T i n T₀ j hSetup C t Ω hΩ e
    obtain ⟨k, hk⟩ := logSquareIntegrableSiegelDerivativeBounds F G fam.connectedReductive K
      rho hsmooth hcalc hmax hrho fam hK _ hTest T i n T₀ j hSetup C t Ω hΩ
    obtain ⟨L, hL, hGrow⟩ := hk v
    obtain ⟨B, hB, hDecay⟩ := hRapid w T i n T₀ j hSetup C t Ω hΩ (k + e)
    refine ⟨B * L, mul_nonneg hB hL, fun _ _ a y hy hyOne => ?_⟩
    let σ := adelicLogHeight F G rho y
    let δ := siegelModulus F G T i n T₀ j a
    let fW := adelicIteratedDirectionalValue hsmooth w (evaluate F G f.val) y
    let gW := adelicIteratedDirectionalValue hsmooth v (evaluate F G g.val) y
    have hσ : 0 < σ := zero_lt_one.trans_le (one_le_adelicLogHeight rho y)
    have hδ : 0 ≤ δ := by
      unfold δ siegelModulus
      exact finprod_nonneg fun _ => finprod_nonneg fun _ => pow_nonneg (NNReal.coe_nonneg _) _
    have hf : ‖fW‖ * σ ^ (k + e) ≤ B * Real.sqrt δ := hDecay a y hy hyOne
    have hg : ‖gW‖ ≤ L * Real.sqrt δ * σ ^ k := hGrow a y hy
    dsimp only [f₀, g₀, act, word]
    rw [evaluate_adelicDirectionalWordEnveloping, evaluate_adelicDirectionalWordEnveloping]
    change ‖fW * star gW‖ ≤ B * L * (δ / σ ^ e)
    rw [norm_mul, show ‖star gW‖ = ‖gW‖ from Complex.norm_conj _, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hσ _)).mpr
    calc
      ‖fW‖ * ‖gW‖ * σ ^ e ≤ ‖fW‖ * (L * Real.sqrt δ * σ ^ k) * σ ^ e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) (pow_nonneg hσ.le _)
      _ = (‖fW‖ * σ ^ (k + e)) * (L * Real.sqrt δ) := by rw [pow_add]; ring
      _ ≤ (B * Real.sqrt δ) * (L * Real.sqrt δ) :=
        mul_le_mul_of_nonneg_right hf (mul_nonneg hL (Real.sqrt_nonneg _))
      _ = B * L * δ := by rw [show (B * Real.sqrt δ) * (L * Real.sqrt δ) =
        B * L * (Real.sqrt δ) ^ 2 by ring, Real.sq_sqrt hδ]
  have hu : u ∈ Submodule.span ℂ (Set.range word) :=
    span_adelicDirectionalWordEnveloping hsmooth ▸ Submodule.mem_top
  have hv : v ∈ Submodule.span ℂ (Set.range word) :=
    span_adelicDirectionalWordEnveloping hsmooth ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨s, rfl⟩ := hv; exact hWord w s
    | zero => simp [map_zero, mul_zero]
    | add a b _ _ ha hb =>
      convert ha.add hb using 1
      funext q
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, star_add, mul_add]
    | smul c a _ ha =>
      convert ha.const_mul (star c) using 1
      funext q
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
  | zero => simp [map_zero, zero_mul]
  | add a b _ _ ha hb =>
    convert ha.add hb using 1
    funext q
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
  | smul c a _ ha =>
    convert ha.const_mul c using 1
    funext q
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Langlands.Global
