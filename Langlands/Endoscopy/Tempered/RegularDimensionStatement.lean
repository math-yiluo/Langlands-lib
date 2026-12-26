import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # The exponents for regular orbital rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

attribute [local instance] TorusExistence.isAffineHom_baseChange

/-- The absolute rank and root count give the two terms of the dimension
formula used for dilation. Every regular orbit has the root count as exponent. -/
def RegularDimensionStatement : Prop :=
  ∀ {F : Type} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (K : Type) [Field K] [Algebra F K] [IsAlgClosed K]
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)),
    Module.finrank F (Space G) = Nat.card p.rootIndex + Module.finrank ℤ (cocharacterLattice p.torus) ∧
    ∀ x : Space G, Regular G x →
      Module.finrank F (LinearMap.ker (LieAlgebra.ad F (Space G) x)) =
        Module.finrank ℤ (cocharacterLattice p.torus) ∧
      KernelRows.orbitDim G x = Nat.card p.rootIndex

end Langlands.Endoscopy.Tempered
