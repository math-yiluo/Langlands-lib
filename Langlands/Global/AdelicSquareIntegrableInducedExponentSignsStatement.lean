import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.CuspidalTestExpansion.TranslateSpan

/-! # Real exponent signs of square-integrable inducing forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

/-- In the nonzero exponent components of an inducing constant term of a form in `A²`,
the real normalized exponent on the smaller split component is a nonpositive
combination of the restrictions of the simple roots of the inducing Levi. -/
def SquareIntegrableInducedExponentSignsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K h₀.isCompact rho hsmooth
          (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
        ∀ (Q : StandardIndex F G fam.i fam.ν), Q ≤ I →
          ∀ (ν : ComplexCharacterParameter F (fam.P Q)) (f : AdelicGroupPoints F G → ℂ),
            f ∈ fam.translateSpan Q (fam.constantTerm Q φ) → f ≠ 0 →
            fam.HasUnnormalizedExponent Q ν f →
            ∃ (m : ℕ) (α : Fin m → characterLattice fam.T) (c : Fin m → ℝ),
              (∀ j, α j ∈ I.val) ∧ (∀ j, c j ≤ 0) ∧
              parameterRealPart F (fam.A Q).toGrp (parameterRestrict (fam.a Q ≫ fam.l Q)
                (ν - halfModulusParameter F (fam.P Q))) =
                  ∑ j, c j ⊗ₜ[ℤ] (fam.f Q ≫ α j)

end Langlands.Global
