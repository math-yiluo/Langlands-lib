import Langlands.GroupScheme.SectionStabilizerComparison
import Langlands.GroupScheme.SchemeActionInvariantOpen
import Langlands.AlgebraicGeometry.FlatHartogs

/-! # The morphism from the section group to the universal stabilizer -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open SchemeAction

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (U : Z.left.Opens)

/-- The homomorphism restricts to the canonical comparison on `U`. -/
def IsSectionExtension
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) : Prop :=
  ∃ e : (baseChange (openSubschemeι U ≫ χ).left).obj (fibreGroup b ε) ≅
      fibreGroup b (openSubschemeι U),
    IsSectionTransport b χ ε (openSubschemeι U) e ∧
    (baseChange U.ι).map f =
      (Descent.pullbackComparison χ.left U.ι (openSubschemeι U ≫ χ).left rfl
        (fibreGroup b ε)).hom ≫ e.hom

/-- Extend the comparison from the orbit of a section over a normal
integral affine action space. -/
def SectionStabilizerExtensionStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [IsAffineHom G.X.hom] [IsSeparated Z.hom] [IsAffine Z.left]
    [IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsIntegrallyClosed Γ(Z.left, ⊤)]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (U : Z.left.Opens)
    (p : G.X ⊗ C ⟶ openSubscheme U)
    [Smooth p.left] [Surjective p.left] [QuasiCompact p.left],
    b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → p ≫ openSubschemeι U = sectionOrbit b ε →
    (∀ x : Z.left, x ∉ U → 2 ≤ ringKrullDim (Z.left.presheaf.stalk x)) →
    ∀ {D : Scheme.{u}} (j : D ⟶ C.left) [IsSchemeTheoreticallyDominant j] [QuasiCompact j],
      IsCommMonObj ((baseChange j).obj (fibreGroup b ε)).X →
      ∃! f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b,
        IsSectionExtension b χ ε U f

end Langlands.GroupScheme.ActionStabilizer
