import Langlands.Representation.NormalizedIntertwining.Archimedean.DistributionTransformLinear
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.TranslateDerivativeExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKPicture
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-!
# Smoothness and equivariance of the distribution transform

For finite measures, the transform `T = distributionTransform F D c ν` maps smooth functions on
`GL_N(F)` to smooth functions, commutes with every right derivative, `R(X) T f = T R(X) f`, and
commutes with right translations, `T (R(y) f) = R(y) (T f)`. The proof differentiates under the
integral sign over the compact group `K`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.DistributionTransformSmooth

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.NormalizedIntertwining.Archimedean

variable {F : Type} [RCLike F] {N : ℕ}

/-- Joint continuity of `(y, k) ↦ (R(Xs) R(y) h)(k)` for a smooth `h`. -/
theorem continuous_translateDerivative (Xs : List (Matrix (Fin N) (Fin N) F))
    {h : Langlands.GeneralLinear N F → ℂ} (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h) :
    Continuous fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
      iteratedRightDerivative F Xs
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) p.1 h) p.2 := by
  obtain ⟨⟨Φ, hΦ, hΦv⟩, -⟩ := translateDerivative_exchange Xs hh
  have hc : Continuous fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
      Φ ((p.2 : Matrix (Fin N) (Fin N) F), (p.1 : Matrix (Fin N) (Fin N) F)) :=
    hΦ.continuousOn.comp_continuous
      ((Units.continuous_val.comp continuous_snd).prodMk
        (Units.continuous_val.comp continuous_fst))
      (fun p => ⟨(p.2).isUnit, (p.1).isUnit⟩)
  convert hc using 1
  funext p
  exact hΦv p.2 p.1

theorem compactSpace_unitaryCompact' : CompactSpace (unitaryCompact F N) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryCompact_set F N)

variable [MeasurableSpace (unitaryCompact F N)] [BorelSpace (unitaryCompact F N)]

/-- One integral of the transform, `g ↦ ∫_K (R(Xs) R(g) f)(k) dν(k)`, is smooth for a smooth
`f` and a finite measure, and its right derivative along `X` is the same integral for
`R(X) f`. -/
theorem integral_smooth (ν : Measure (unitaryCompact F N)) [IsFiniteMeasure ν]
    (Xs : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => ∫ k, iteratedRightDerivative F Xs
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
        (k : Langlands.GeneralLinear N F) ∂ν) ∧
      ∀ X : Matrix (Fin N) (Fin N) F,
        rightDerivative (matrixModel F N) X (fun g => ∫ k, iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
          (k : Langlands.GeneralLinear N F) ∂ν) =
        fun g => ∫ k, iteratedRightDerivative F Xs
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
            (rightDerivative (matrixModel F N) X f))
          (k : Langlands.GeneralLinear N F) ∂ν := by
  have := compactSpace_unitaryCompact' (F := F) (N := N)
  let Φ : List (Matrix (Fin N) (Fin N) F) → unitaryCompact F N →
      Langlands.GeneralLinear N F → ℂ := fun a x g =>
    iteratedRightDerivative F Xs (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g
      (iteratedRightDerivative F a f)) (x : Langlands.GeneralLinear N F)
  have hsa : ∀ a, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (iteratedRightDerivative F a f) :=
    contMDiff_iteratedRightDerivative hf
  have hjoint : ∀ a, Continuous fun p : Langlands.GeneralLinear N F × unitaryCompact F N =>
      Φ a p.2 p.1 := fun a =>
    (continuous_translateDerivative Xs (hsa a)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have key := Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives
    (E := Matrix (Fin N) (Fin N) F) (G := Langlands.GeneralLinear N F)
    (μ := ν) (f := Φ) (fun X a => X :: a)
    (fun a x => contMDiff_iteratedRightDerivative_translate Xs (hsa a)
      (x : Langlands.GeneralLinear N F))
    (fun a x X => by
      funext g
      exact (translateDerivative_exchange Xs (hsa a)).2 X (x : Langlands.GeneralLinear N F) g)
    (fun a g => (integrable_distributionIntegrand ν Xs (hsa a) g).aestronglyMeasurable)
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

section Transform

variable {r : ℕ} (D : Fin r → List (Matrix (Fin N) (Fin N) F)) (c : Fin r → ℂ)
  (ν : Fin r → Measure (unitaryCompact F N))

/-- For finite measures, the transform of a smooth function is smooth and commutes with every
right derivative. -/
theorem distributionTransform_smooth (hν : ∀ j, IsFiniteMeasure (ν j))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (distributionTransform F D c ν f) ∧
      ∀ X : Matrix (Fin N) (Fin N) F,
        rightDerivative (matrixModel F N) X (distributionTransform F D c ν f) =
          distributionTransform F D c ν (rightDerivative (matrixModel F N) X f) := by
  let I : Fin r → (Langlands.GeneralLinear N F → ℂ) → Langlands.GeneralLinear N F → ℂ :=
    fun j h g => ∫ k, iteratedRightDerivative F (D j)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g h)
      (k : Langlands.GeneralLinear N F) ∂(ν j)
  have hQ : ∀ h, distributionTransform F D c ν h = ∑ j, c j • I j h := by
    intro h
    funext g
    simp only [distributionTransform, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, I]
  have hI : ∀ j, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (I j f) ∧
      ∀ X, rightDerivative (matrixModel F N) X (I j f) =
        I j (rightDerivative (matrixModel F N) X f) := fun j => by
    have := hν j
    exact integral_smooth (ν j) (D j) hf
  have hterm : ∀ j, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (c j • I j f) := fun j =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (contMDiff_const.prodMk_space (hI j).1)
  refine ⟨?_, fun X => ?_⟩
  · rw [hQ]
    have h := contMDiff_finsetSum (t := Finset.univ) (fun j _ => hterm j)
    convert h using 1
    funext g
    simp
  · rw [hQ, hQ, rightDerivative_finsetSum Finset.univ _ hterm X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rightDerivative_smul (hI j).1, (hI j).2 X]

/-- For finite measures, the transform commutes with iterated right derivatives of smooth
functions. -/
theorem iteratedRightDerivative_distributionTransform (hν : ∀ j, IsFiniteMeasure (ν j))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs (distributionTransform F D c ν f) =
        distributionTransform F D c ν (iteratedRightDerivative F Xs f)
  | [] => rfl
  | X :: Xs => by
    change rightDerivative (matrixModel F N) X
        (iteratedRightDerivative F Xs (distributionTransform F D c ν f)) =
      distributionTransform F D c ν
        (rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f))
    rw [iteratedRightDerivative_distributionTransform hν hf Xs]
    exact (distributionTransform_smooth D c ν hν
      (contMDiff_iteratedRightDerivative hf Xs)).2 X

end Transform

end Langlands.NormalizedIntertwining.Archimedean.DistributionTransformSmooth
