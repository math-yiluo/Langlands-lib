import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockFlatWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation

/-!
# Linearity, equivariance and flatness of the Levi product transform

The Levi product transform `Q = leviDistributionTransform B D c ν` of finite measures and
skew-Hermitian words is linear on smooth functions, commutes with right translations, and
commutes with multiplication by the weights `h_t` of a flat weight of `B`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape
  FlatSection

variable {F : Type} [RCLike F] {N : ℕ}

/-- The character `m ↦ ∏_i |det m_i|_F^{t_i}` is trivial on the compact block Levi. -/
theorem leviPower_unitaryCompact (B : BlockShape N) (t : Fin B.length → ℂ)
    (k : ∀ i, unitaryCompact F (B.size i)) :
    leviPower B t (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) = 1 := by
  unfold leviPower
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Shahidi.complexPower_apply, PrincipalSeries.normalizedDeterminantAbs_eq_one (k i).2]
  simp

namespace FlatWeight

variable {B : BlockShape N} (h : FlatWeight F B)

theorem toFun_add (s t : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F) :
    h.toFun (s + t) g = h.toFun s g * h.toFun t g := by
  simp only [toFun, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.exp_add]

theorem toFun_zero (g : Langlands.GeneralLinear N F) : h.toFun 0 g = 1 := by
  simp [toFun]

/-- The weights are invariant under left multiplication by the compact block Levi. -/
theorem apply_compactLevi_mul (t : Fin B.length → ℂ) {y : Langlands.GeneralLinear N F}
    (hy : y ∈ compactLevi F B) (g : Langlands.GeneralLinear N F) :
    h.toFun t (y * g) = h.toFun t g := by
  obtain ⟨k, rfl⟩ := hy
  rw [h.apply_mul_left_levi, leviPower_unitaryCompact, one_mul]

theorem smooth_flat (t : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (h.flat t f) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((h.smooth_toFun t).prodMk_space hf)

theorem flat_flat (s t : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ) :
    h.flat s (h.flat t f) = h.flat (s + t) f := by
  funext g
  simp only [flat, h.toFun_add]
  ring

theorem flat_zero (f : Langlands.GeneralLinear N F → ℂ) : h.flat 0 f = f := by
  funext g
  simp only [flat, h.toFun_zero, one_mul]

end FlatWeight

/-- A constant multiple of a smooth function is smooth. -/
theorem smooth_const_mul (a : ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (a • f) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (contMDiff_const.prodMk_space hf)

/-- The compact groups `K_n` are compact spaces. -/
theorem compactSpace_unitaryCompact (n : ℕ) : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryCompact_set F n)

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- The integrands of the Levi product transform are integrable for finite measures. -/
theorem integrable_leviIntegrand (B : BlockShape N) (ν : ∀ i, Measure (unitaryCompact F (B.size i)))
    (hν : ∀ i, IsFiniteMeasure (ν i)) (Xs : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (g : Langlands.GeneralLinear N F) :
    Integrable (fun k : (∀ i, unitaryCompact F (B.size i)) => iteratedRightDerivative F Xs
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
        (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F)))
      (Measure.pi ν) := by
  have := hν
  have := fun n => compactSpace_unitaryCompact (F := F) n
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  have hc : Continuous fun k : (∀ i, unitaryCompact F (B.size i)) => iteratedRightDerivative F Xs
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F)) :=
    (continuous_iteratedRightDerivative_rightTranslation hf Xs).comp
      (continuous_const.prodMk (continuous_leviEmbedding_unitaryCompact B))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Transform

variable (B : BlockShape N) {r : Fin B.length → ℕ}
  (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
  (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))

/-- The Levi product transform is additive on smooth functions. -/
theorem leviDistributionTransform_add (hν : ∀ i j, IsFiniteMeasure (ν i j))
    {f₁ f₂ : Langlands.GeneralLinear N F → ℂ} (hf₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₂) :
    leviDistributionTransform B D c ν (f₁ + f₂) =
      leviDistributionTransform B D c ν f₁ + leviDistributionTransform B D c ν f₂ := by
  funext g
  simp only [leviDistributionTransform, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h₁ := integrable_leviIntegrand B (fun i => ν i (j i)) (fun i => hν i (j i))
    (leviWord B fun i => D i (j i)) hf₁ g
  have h₂ := integrable_leviIntegrand B (fun i => ν i (j i)) (fun i => hν i (j i))
    (leviWord B fun i => D i (j i)) hf₂ g
  rw [← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have e : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (f₁ + f₂) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f₁ +
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f₂ := map_add _ _ _
  have hs₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f₁) :=
    hf₁.comp contMDiff_mul_right
  have hs₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f₂) :=
    hf₂.comp contMDiff_mul_right
  simp only
  rw [e, iteratedRightDerivative_add hs₁ hs₂]
  rfl

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- The Levi product transform is homogeneous on smooth functions. -/
theorem leviDistributionTransform_smul (a : ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    leviDistributionTransform B D c ν (a • f) = a • leviDistributionTransform B D c ν f := by
  funext g
  simp only [leviDistributionTransform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← integral_const_mul a]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have e : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (a • f) =
      a • Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f := map_smul _ _ _
  have hs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f) :=
    hf.comp contMDiff_mul_right
  simp only
  rw [e, iteratedRightDerivative_smul hs]
  rfl

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- The Levi product transform commutes with right translations. -/
theorem leviDistributionTransform_rightTranslation (y : Langlands.GeneralLinear N F)
    (f : Langlands.GeneralLinear N F → ℂ) :
    leviDistributionTransform B D c ν (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) y f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) y
        (leviDistributionTransform B D c ν f) := by
  funext g
  have e : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) y f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (g * y) f := by
    funext z
    change f (z * g * y) = f (z * (g * y))
    rw [mul_assoc]
  change ∑ j : (∀ i, Fin (r i)), (∏ i, c i (j i)) * ∫ k, iteratedRightDerivative F
      (leviWord B fun i => D i (j i)) (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) y f))
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
        ∂(Measure.pi fun i => ν i (j i)) = _
  rw [e]
  rfl

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- The Levi product transform commutes with multiplication by the weights of a flat weight. -/
theorem leviDistributionTransform_flat (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (h : FlatWeight F B) (t : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    leviDistributionTransform B D c ν (h.flat t f) =
      h.flat t (leviDistributionTransform B D c ν f) := by
  funext g
  change ∑ j : (∀ i, Fin (r i)), (∏ i, c i (j i)) * ∫ k, iteratedRightDerivative F
      (leviWord B fun i => D i (j i))
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (h.flat t f))
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
        ∂(Measure.pi fun i => ν i (j i)) =
    h.toFun t g * ∑ j : (∀ i, Fin (r i)), (∏ i, c i (j i)) * ∫ k, iteratedRightDerivative F
      (leviWord B fun i => D i (j i))
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
        ∂(Measure.pi fun i => ν i (j i))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← integral_const_mul (h.toFun t g)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hsm1 : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (h.flat t f)) :=
    (h.smooth_flat t hf).comp contMDiff_mul_right
  have hsm2 : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f) :=
    hf.comp contMDiff_mul_right
  have heq : Set.EqOn (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (h.flat t f))
      (h.toFun t g • Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
      (compactLevi F B) := by
    intro y hy
    change h.toFun t (y * g) * f (y * g) = h.toFun t g * f (y * g)
    rw [h.apply_compactLevi_mul t hy]
  have hloc := iteratedRightDerivative_eqOn_compactLevi B hsm1
    (smooth_const_mul (h.toFun t g) hsm2) heq _
    (mem_compactLeviDirections_of_mem_leviWord B fun i => hD i (j i))
    (leviEmbedding_mem_compactLevi B k)
  simp only
  rw [hloc, iteratedRightDerivative_smul hsm2]
  rfl

end Transform

end Langlands.NormalizedIntertwining.Archimedean
