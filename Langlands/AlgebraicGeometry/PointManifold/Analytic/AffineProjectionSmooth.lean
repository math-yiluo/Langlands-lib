import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineVanishingSmooth
import Langlands.Analysis.SeveralComplex.FiniteProjectionTangent
import Mathlib.Algebra.MvPolynomial.Derivation

/-! # Affine smoothness from a finite projection

The proof of `reducedSubmanifoldSmooth` uses a finite projection to recover the tangent space
of the closed analytic set from polynomial vanishing. A point derivation of the ambient
algebra pulls back along its polynomial presentation, with values on the variables given by
the corresponding ambient tangent vector. This identifies the annihilator of the vanishing
ideal with the derivatives of a local parametrization.
-/

open Filter Function MvPolynomial
open scoped Topology

noncomputable section

namespace Langlands.AlgebraicGeometry.PointManifold.Analytic

open Langlands.Analysis.SeveralComplex

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Pull back a point derivation to the polynomial algebra on the chosen generators. -/
private def pullPolynomialDerivation {m : ℕ} (a : Fin m → A) (χ : A →ₐ[ℂ] ℂ) :
    letI := pointAlgebra χ
    letI := pointAlgebra (aeval fun i => χ (a i))
    Derivation ℂ A ℂ → Derivation ℂ (MvPolynomial (Fin m) ℂ) ℂ := by
  letI := pointAlgebra χ
  letI := pointAlgebra (aeval fun i => χ (a i))
  intro D
  refine Derivation.mk' (D.toLinearMap.comp (aeval a).toLinearMap) ?_
  intro F G
  change D (aeval a (F * G)) =
    aeval (fun i => χ (a i)) F * D (aeval a G) + aeval (fun i => χ (a i)) G * D (aeval a F)
  rw [map_mul, D.leibniz]
  change χ (aeval a F) * D (aeval a G) + χ (aeval a G) * D (aeval a F) = _
  simp only [comp_aeval_apply]

private theorem pullPolynomialDerivation_apply {m : ℕ} (a : Fin m → A) (χ : A →ₐ[ℂ] ℂ) :
    letI := pointAlgebra χ
    ∀ (D : Derivation ℂ A ℂ) (F : MvPolynomial (Fin m) ℂ),
      pullPolynomialDerivation a χ D F = D (aeval a F) := by
  intros
  rfl

/-- A finite projection with invertible derivative on the local parametrization supplies
standard smooth principal neighborhoods in the affine quotient by the vanishing ideal. -/
theorem exists_isStandardSmoothOfRelativeDimension_away_of_projection {N m d : ℕ}
    (hA : Algebra.IsStandardSmoothOfRelativeDimension N ℂ A) (a : Fin m → A)
    (ha : Surjective (aeval a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A))
    (I : Ideal A) (q : (Fin d → ℂ) → (A →ₐ[ℂ] ℂ))
    (z : Fin d → ℂ) (hq : ∀ b, DifferentiableAt ℂ (fun x => q x b) z)
    (hI : ∀ b ∈ I, ∀ᶠ x in 𝓝 z, q x b = 0)
    (D : FiniteProjectionData (Fin m) (Fin d))
    (hdense : ∀ y ∈ D.Y, y ∈ closure {y' | y' ∈ D.Y ∧ eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin d → ℂ) → Fin m → ℂ) (x : Fin d → ℂ), AnalyticAt ℂ u x ∧ u x = y ∧
        (∀ᶠ x' in 𝓝 x, u x' ∈ D.Y) ∧ Injective (fderiv ℂ u x))
    (hu : AnalyticAt ℂ (fun x i => q x (a i)) z)
    (huY : ∀ᶠ x in 𝓝 z, (fun i => q x (a i)) ∈ D.Y)
    (hcover : ∀ U ∈ 𝓝 z, ∃ V ∈ 𝓝 (fun i => q z (a i)),
      V ∩ D.Y ⊆ (fun x i => q x (a i)) '' U)
    (hbij : Bijective (fderiv ℂ (fun x => polyMap D.P (fun i => q x (a i))) z))
    (hvan : ∀ F : MvPolynomial (Fin m) ℂ, (∀ y ∈ D.Y, eval y F = 0) → aeval a F ∈ I) :
    ∃ c : A, q z c ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension d ℂ
      (Localization.Away (Ideal.Quotient.mk I c)) := by
  let u (x : Fin d → ℂ) (i : Fin m) := q x (a i)
  let p (i : Fin d) := aeval a (D.P i)
  have hp : (fun x i => q x (p i)) = fun x => polyMap D.P (u x) := by
    funext x i
    exact comp_aeval_apply a (q x) _
  have hdiff : DifferentiableAt ℂ (fun x => polyMap D.P (u x)) z :=
    (analyticAt_polyMap D.P (u z)).differentiableAt.comp z hu.differentiableAt
  have hp' : HasFDerivAt (fun x i => q x (p i)) (fderiv ℂ (fun x => polyMap D.P (u x)) z) z := by
    rw [hp]
    exact hdiff.hasFDerivAt
  refine exists_isStandardSmoothOfRelativeDimension_away_vanishing hA I q z hq hI p
    hp' hbij ?_
  let := pointAlgebra (q z)
  let := pointAlgebra (aeval (u z))
  intro E hE
  let w (i : Fin m) := E (a i)
  have hpoly (F : MvPolynomial (Fin m) ℂ) :
      DifferentiableAt ℂ (fun y : Fin m → ℂ => aeval y F) (u z) :=
    (AnalyticOnNhd.eval_mvPolynomial F (u z) trivial).differentiableAt
  have heq : pullPolynomialDerivation a (q z) E =
      evaluationDerivation (fun y : Fin m → ℂ => aeval y) (u z) w hpoly := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [pullPolynomialDerivation_apply, aeval_X, evaluationDerivation_apply]
    simp only [aeval_X]
    let l := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i
    change w i = fderiv ℂ l (u z) w
    rw [l.hasFDerivAt.fderiv]
    rfl
  have hv : ∀ F : MvPolynomial (Fin m) ℂ, (∀ y ∈ D.Y, eval y F = 0) →
      fderiv ℂ (fun y => eval y F) (u z) w = 0 := by
    intro F hF
    change evaluationDerivation (fun y : Fin m → ℂ => aeval y) (u z) w hpoly F = 0
    rw [← heq, pullPolynomialDerivation_apply]
    exact hE _ (hvan F hF)
  obtain ⟨v, hv⟩ := D.mem_range_fderiv_of_forall_fderiv_eq_zero (by simp) hdense hloc
    hu huY hcover hbij hv
  have hgen : pullPolynomialDerivation a (q z) (evaluationDerivation q z v hq) =
      pullPolynomialDerivation a (q z) E := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [pullPolynomialDerivation_apply, aeval_X, evaluationDerivation_apply]
    rw [fderiv_apply (Φ := u) hu.differentiableAt i]
    exact congrFun hv i
  refine ⟨v, Derivation.ext fun b => ?_⟩
  obtain ⟨F, rfl⟩ := ha b
  simpa only [pullPolynomialDerivation_apply] using
    congrArg (fun J => J F) hgen

end Langlands.AlgebraicGeometry.PointManifold.Analytic
