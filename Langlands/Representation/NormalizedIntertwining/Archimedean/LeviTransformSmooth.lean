import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat
import Langlands.Representation.NormalizedIntertwining.Archimedean.TranslateDerivativeExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKPicture
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-!
# Smoothness of the Levi product transform

For finite measures, the Levi product transform `Q = leviDistributionTransform B D c ν` maps
smooth functions on `GL_N(F)` to smooth functions and commutes with every right derivative:
`R(X) Q f = Q R(X) f`. The proof differentiates under the integral sign over the compact group
`K_M`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- The invariant derivative of the Library's parametric-integral theory is the right
derivative. -/
theorem groupDirectionalValue_eq_rightDerivative (X : Matrix (Fin N) (Fin N) F)
    (f : Langlands.GeneralLinear N F → ℂ) :
    Langlands.Geometry.Manifold.groupDirectionalValue (matrixModel F N) X f =
      rightDerivative (matrixModel F N) X f :=
  rfl

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- One integral of the Levi product transform, `g ↦ ∫_{K_M} (R(Xs) R(g) f)(k) dν(k)`, is smooth
for a smooth `f` and a product of finite measures, and its right derivative along `X` is the same
integral for `R(X) f`. -/
theorem leviIntegral_smooth (B : BlockShape N) (ν : ∀ i, Measure (unitaryCompact F (B.size i)))
    (hν : ∀ i, IsFiniteMeasure (ν i)) (Xs : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => ∫ k, iteratedRightDerivative F Xs
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
        (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
        ∂(Measure.pi ν)) ∧
      ∀ X : Matrix (Fin N) (Fin N) F,
        rightDerivative (matrixModel F N) X (fun g => ∫ k, iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
          (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
          ∂(Measure.pi ν)) =
        fun g => ∫ k, iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
            (rightDerivative (matrixModel F N) X f))
          (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
          ∂(Measure.pi ν) := by
  have := hν
  have := fun n => compactSpace_unitaryCompact (F := F) n
  let emb : (∀ i, unitaryCompact F (B.size i)) → Langlands.GeneralLinear N F :=
    fun k => B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F)
  let Φ : List (Matrix (Fin N) (Fin N) F) → (∀ i, unitaryCompact F (B.size i)) →
      Langlands.GeneralLinear N F → ℂ := fun a x g =>
    iteratedRightDerivative F Xs (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
      (iteratedRightDerivative F a f)) (emb x)
  have hsa : ∀ a, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (iteratedRightDerivative F a f) :=
    contMDiff_iteratedRightDerivative hf
  have hjoint : ∀ a, Continuous fun p : Langlands.GeneralLinear N F ×
      (∀ i, unitaryCompact F (B.size i)) => Φ a p.2 p.1 := fun a =>
    (continuous_iteratedRightDerivative_rightTranslation (hsa a) Xs).comp
      (continuous_fst.prodMk ((continuous_leviEmbedding_unitaryCompact B).comp continuous_snd))
  have key := Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives
    (E := Matrix (Fin N) (Fin N) F) (G := Langlands.GeneralLinear N F)
    (μ := Measure.pi ν) (f := Φ) (fun X a => X :: a)
    (fun a x => contMDiff_iteratedRightDerivative_translate Xs (hsa a) (emb x))
    (fun a x X => by
      funext g
      exact (translateDerivative_exchange Xs (hsa a)).2 X (emb x) g)
    (fun a g => (integrable_leviIntegrand B ν hν Xs (hsa a) g).aestronglyMeasurable)
    (fun a g₀ => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (((hjoint a).comp (Continuous.prodMk_right g₀)).continuousOn)
      refine ⟨_, (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun g x => ‖Φ a x g‖ < C + 1) fun x _ => ?_), fun _ => C + 1,
        integrable_const _, fun x g hg => (hg x (Set.mem_univ x)).le⟩
      have hlt : ‖Φ a x g₀‖ < C + 1 := (hC x (Set.mem_univ x)).trans_lt (lt_add_one C)
      exact ((continuous_norm.comp (hjoint a)).continuousAt.eventually_lt
        continuousAt_const hlt))
  exact ⟨key.1 [], fun X => key.2 [] X⟩

/-- For finite measures, the Levi product transform of a smooth function is smooth and commutes
with every right derivative. -/
theorem leviDistributionTransform_smooth (B : BlockShape N) {r : Fin B.length → ℕ}
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (hν : ∀ i j, IsFiniteMeasure (ν i j)) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (leviDistributionTransform B D c ν f) ∧
      ∀ X : Matrix (Fin N) (Fin N) F,
        rightDerivative (matrixModel F N) X (leviDistributionTransform B D c ν f) =
          leviDistributionTransform B D c ν (rightDerivative (matrixModel F N) X f) := by
  let I : (∀ i, Fin (r i)) → (Langlands.GeneralLinear N F → ℂ) →
      Langlands.GeneralLinear N F → ℂ := fun j h g => ∫ k, iteratedRightDerivative F
        (leviWord B fun i => D i (j i))
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g h)
        (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
        ∂(Measure.pi fun i => ν i (j i))
  have hQ : ∀ h, leviDistributionTransform B D c ν h = ∑ j, (∏ i, c i (j i)) • I j h := by
    intro h
    funext g
    simp only [leviDistributionTransform, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, I]
  have hI : ∀ j, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (I j f) ∧
      ∀ X, rightDerivative (matrixModel F N) X (I j f) =
        I j (rightDerivative (matrixModel F N) X f) := fun j =>
    leviIntegral_smooth B (fun i => ν i (j i)) (fun i => hν i (j i))
      (leviWord B fun i => D i (j i)) hf
  have hterm : ∀ j, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ((∏ i, c i (j i)) • I j f) :=
    fun j => smooth_const_mul _ (hI j).1
  refine ⟨?_, fun X => ?_⟩
  · rw [hQ]
    have h := contMDiff_finsetSum (t := Finset.univ) (fun j _ => hterm j)
    convert h using 1
    funext g
    simp
  · rw [hQ, hQ, rightDerivative_finsetSum Finset.univ _ hterm X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rightDerivative_smul (hI j).1, (hI j).2 X]

end Langlands.NormalizedIntertwining.Archimedean
