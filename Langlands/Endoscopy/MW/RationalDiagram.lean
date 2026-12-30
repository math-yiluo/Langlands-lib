import Langlands.Endoscopy.MW.RegularTorusGraph
import Langlands.Endoscopy.MW.NormGalois

/-! # Rational diagrams in the contracted product -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer CentralFibre
universe u
attribute [local instance] SplitPinning.towerAffine

namespace SpaceNorm
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
  (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β) (S : EndoscopicSpace N.P α H)
local notation "Ω" => AlgebraicClosure F
local notation "αk" => Functor.mapIso (baseChange (toAlgebraicClosure F)) α

/-- The graph of the transported torus map is defined over the ground field. -/
def GraphDescends (x : SpaceGroup Ω G) (y : SpaceGroup Ω H) : Prop :=
  ∀ σ a b, TorusGraph N x y a b ↔
    TorusGraph N x y (rationalConjugate F Ω G σ a) (rationalConjugate F Ω H σ b)

/-- Coordinates of a semisimple match before imposing descent of its torus map. -/
def Simultaneous (δ : S.Fixed) (p : rationalPoints G) (x : SpaceGroup Ω G) (y : SpaceGroup Ω H) :
    Prop :=
  ∃ e : Origins N.P αk, ∃ t,
    (rationalTwist αk).conj x (N.sourceT t * e.val) = rationalExtend F Ω G p ∧
    S.space.conj y (S.pair (N.targetT (N.ξPoints t)) (classOf e)) = δ.val

/-- Rational correspondence for semisimple elements in pinned coordinates. -/
def Diagram (δ : S.Fixed) (p : rationalPoints G) : Prop :=
  ∃ x y, Simultaneous N S δ p x y ∧ GraphDescends N x y

/-- The set of strongly regular corresponding pairs in the induced space. -/
def D : Set (S.Fixed × rationalPoints G) :=
  {z | Nonempty (RegularModel α z.2) ∧ rationalExtend F Ω G z.2 ∈ image N S z.1.val}

/-- Relevance of an endoscopic space, allowing its fixed point set to be empty. -/
def Relevant : Prop := (D N S).Nonempty

end SpaceNorm
open SpaceNorm

/-- Every simultaneous realization of a rational match with strongly regular
source gives a diagram. On this locus diagram correspondence and geometric
matching coincide. -/
def RationalDiagramStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β)
    (S : EndoscopicSpace N.P α H) {ξ} (φ : SpaceGroup (AlgebraicClosure F) H ≃ S.Points),
    S.IsInduced ξ → Independent N S → Coordinates N S φ →
    N.WeylCompatibility → (∀ σ, GaloisSquare N σ) →
    (∀ δ p, Nonempty (RegularModel α p) →
      ∀ x y, Simultaneous N S δ p x y → GraphDescends N x y) ∧
    (∀ δ p, (δ, p) ∈ D N S ↔ Nonempty (RegularModel α p) ∧ Diagram N S δ p) ∧
    (Relevant N S ↔ ∃ δ p, Nonempty (RegularModel α p) ∧ Diagram N S δ p)

end Langlands.Endoscopy.MW
