import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.Global.AdelicTemperedVanishingReduction

/-! # Signs of exponents of square-integrable inducing forms -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RealTorusSpace

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

/-- The simple roots of the inducing Levi omitted by the smaller parabolic. -/
abbrev OmittedLeviSimpleRoot (I I₁ : Idx) : Type :=
  {α : simpleRelativeRoots fam.i fam.ν // α.val ∈ I.val ∧ α.val ∉ I₁.val}

/-- The real part of a normalized parameter is strictly negative in the relative
simple-root coordinates of the smaller split component inside the inducing Levi. -/
def HasNegativeRelativeExponentCoefficients (I I₁ : Idx)
    [Fintype (fam.OmittedLeviSimpleRoot I I₁)] (mu : ComplexCharacterParameter F (fam.P I₁)) : Prop :=
  let restrict := rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f I₁))
  ∃ d : fam.OmittedLeviSimpleRoot I I₁ → ℝ, (∀ α, d α < 0) ∧
    restrict (fam.chamberEmbedding I₁ (parameterRealPart F (fam.P I₁) mu)) =
      restrict (∑ α : fam.OmittedLeviSimpleRoot I I₁, d α ⊗ₜ[ℤ] α.val.val)

end StandardParabolicFamily

/-- The nonzero normalized exponent components of a proper constant term of a
square-integrable inducing form have strictly negative relative simple-root coefficients
in the inducing Levi. The supplied decomposition is that of the actual ambient constant term. -/
def SquareIntegrableConstantTermExponentSignsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
    (∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ (hKmin : IsIwasawaCompact (fam.p fam.bot) K)
      {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKmin.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (I₁ : StandardIndex F G fam.i fam.ν) [Fintype (fam.OmittedLeviSimpleRoot I I₁)], I₁ < I →
      ∀ (s : Finset (ComplexCharacterParameter F (fam.P I₁)))
        (c : ComplexCharacterParameter F (fam.P I₁) → AdelicGroupPoints F G → ℂ),
        fam.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom)
          rho I₁ (fam.constantTerm I₁ φ) s c →
        ∀ mu ∈ s, c mu ≠ 0 → fam.HasNegativeRelativeExponentCoefficients I I₁ mu

end Langlands.Global
