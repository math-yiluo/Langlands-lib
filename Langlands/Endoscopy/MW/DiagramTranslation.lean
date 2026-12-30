import Langlands.Endoscopy.MW.RationalDiagram

/-! # Rational translations of a semisimple diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer SpaceNorm
universe u
attribute [local instance] SplitPinning.towerAffine

/-- The morphism of tori in a rational diagram gives a unique rational
translation on the target for each rational source torus element. The same
conjugators work after translation, even at singular semisimple points. -/
def DiagramTranslationStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β)
    (S : EndoscopicSpace N.P α H) {ξ}, S.IsInduced ξ →
    ∀ (T : TwistedSpace (rationalPoints H) S.Fixed), S.Restricts T →
    ∀ (x : SpaceGroup (AlgebraicClosure F) G) (y : SpaceGroup (AlgebraicClosure F) H),
      GraphDescends N x y → ∀ a : rationalPoints G,
      x * rationalExtend F (AlgebraicClosure F) G a * x⁻¹ ∈ N.sourceT.range →
      ∃! b : rationalPoints H,
        TorusGraph N x y (rationalExtend F (AlgebraicClosure F) G a)
          (rationalExtend F (AlgebraicClosure F) H b) ∧
        ∀ δ p, Simultaneous N S δ p x y →
          Simultaneous N S (T.left b δ) (a * p) x y ∧
          Diagram N S (T.left b δ) (a * p) ∧
          ((T.left b δ, a * p) ∈ D N S ↔ Nonempty (RegularModel α (a * p)))

end Langlands.Endoscopy.MW
