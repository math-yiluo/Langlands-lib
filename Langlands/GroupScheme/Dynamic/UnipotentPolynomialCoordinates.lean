import Langlands.GroupScheme.Dynamic.SmoothOverRing
import Langlands.GroupScheme.Dynamic.UnipotentMonomorphism
import Langlands.CommutativeAlgebra.GradedSmoothLocalPolynomial

/-! # Homogeneous polynomial coordinates on a dynamic unipotent subgroup over a local domain -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Corepresented

open CommutativeAlgebra DynamicSmooth DynamicSmoothRing

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  {e : (F ⋙ forget GrpCat).CorepresentableBy B}

/-- The coordinate ring `B ⧸ J` of the dynamic unipotent subgroup of a smooth corepresented
group is formally smooth. -/
theorem formallySmooth_unipotentQuotient [Algebra.Smooth R B]
    (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e) :
    Algebra.FormallySmooth R (B ⧸ unipotentIdeal χ) := by
  have : Algebra.FormallySmooth R (B ⧸ parabolicIdeal χ) := formallySmooth_parabolic χ
  exact formallySmooth_of_algSpec_retract
    (A := quotientAlgebra (parabolicIdeal χ))
    (A' := quotientAlgebra (unipotentIdeal χ))
    (lift (𝟙 _) 1 ≫ (multiplicationIso χ).hom)
    ((multiplicationIso χ).inv ≫ fst _ _)
    (lift_comp_hom_comp_inv_comp_fst 1 (multiplicationIso χ))

/-- **Homogeneous polynomial coordinates on `U_G(χ)`.** Over a Noetherian local domain `R`, the
coordinate ring `B ⧸ J` of the dynamic unipotent subgroup `U_G(χ)` of a smooth corepresented
group is a polynomial algebra over `R` on finitely many elements, homogeneous of positive
degrees for the grading induced by `χ`. -/
theorem exists_homogeneous_unipotent_coordinates [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra.Smooth R B] (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → B ⧸ unipotentIdeal χ), (∀ i, 0 < d i) ∧
      (∀ i, y i ∈ GradedLine.homog (isGrading_unipCoaction χ) (d i)) ∧
      Function.Bijective
        (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] B ⧸ unipotentIdeal χ) := by
  have : Algebra.FormallySmooth R (B ⧸ unipotentIdeal χ) := formallySmooth_unipotentQuotient χ
  have : Algebra.FiniteType R (B ⧸ unipotentIdeal χ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R (unipotentIdeal χ))
      Ideal.Quotient.mk_surjective
  exact GradedLine.exists_homogeneous_aeval_bijective_of_formallySmooth
    (isGrading_unipCoaction χ) (fun a n hn => unipCoaction_coeff_neg χ a hn)
    (RelativeUnipotent.unipotentAugmentation χ)
    (fun a => RelativeUnipotent.unipCoaction_zero χ a)

end Langlands.GroupScheme.Corepresented
