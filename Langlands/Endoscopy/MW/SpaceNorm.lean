import Langlands.Endoscopy.MW.RootCentre
import Langlands.Endoscopy.MW.EndoscopicSpace
import Langlands.Endoscopy.TwistedTransferFactor.Norm

/-! # Geometric correspondence on the contracted product -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine

namespace SpaceNorm
variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F k H ≅ baseChanged F k H}

variable (N : NormChart ((baseChange (baseMap F k)).mapIso α) β) (S : EndoscopicSpace N.P α H)

/-- Allow every origin preserving the source pinning. The target coordinate
of the origin is its class in the twisted centre. -/
def image (b : S.Points) : Set (SpaceGroup k G) :=
  {a | ∃ e : Origins N.P ((baseChange (baseMap F k)).mapIso α), ∃ t x y,
    (rationalTwist ((baseChange (baseMap F k)).mapIso α)).conj x (N.sourceT t * e.val) = a ∧
    S.space.conj y (S.pair (N.targetT (N.ξPoints t)) (classOf e)) = b}

/-- Change of the pinned origin can be absorbed in the common torus parameter. -/
def Independent : Prop :=
  ∀ (e f : Origins N.P ((baseChange (baseMap F k)).mapIso α)) t, ∃ s,
    N.sourceT t * e.val = N.sourceT s * f.val ∧
    S.pair (N.targetT (N.ξPoints t)) (classOf e) =
      S.pair (N.targetT (N.ξPoints s)) (classOf f)

/-- The geometric target chart takes the second origin to the class of the first. -/
def Coordinates (φ : SpaceGroup k H ≃ S.Points) : Prop :=
  (∃ e : Origins N.P ((baseChange (baseMap F k)).mapIso α), e.val = N.e ∧
    ∀ g, φ (g * N.e') = S.pair g (classOf e)) ∧
  (∀ g b, φ ((rationalTwist β).left g b) = S.space.left g (φ b) ∧
    φ ((rationalTwist β).right b g) = S.space.right (φ b) g ∧
    φ ((rationalTwist β).conj g b) = S.space.conj g (φ b)) ∧
  ∀ b, image N S (φ b) = classImage N b

/-- On geometric semisimple classes the correspondence is surjective and
has a single source class at each target class. -/
def ClassMap (φ : SpaceGroup k H ≃ S.Points) : Prop :=
  (∀ a, PreservesPair ((baseChange (baseMap F k)).mapIso α) a ↔ ∃ b, a ∈ image N S b) ∧
  ∀ b, ((image N S b).Nonempty ↔ PreservesPair β (φ.symm b)) ∧
    (∀ y, image N S (S.space.conj y b) = image N S b) ∧
    ∀ a ∈ image N S b, image N S b =
      Set.range (fun x => (rationalTwist ((baseChange (baseMap F k)).mapIso α)).conj x a) ∧
      (StronglyGRegular N (φ.symm b) ↔ GeometricallyStrong ((baseChange (baseMap F k)).mapIso α) a)

end SpaceNorm
open SpaceNorm

/-- Comparison of the two descriptions of geometric matching, including
arbitrary origins and the relative strong locus. -/
def SpaceNormStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (β : baseChanged F k H ≅ baseChanged F k H)
    (N : NormChart ((baseChange (baseMap F k)).mapIso α) β)
    (S : EndoscopicSpace N.P α H)
    {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)},
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    Independent N S ∧ ∃! φ : SpaceGroup k H ≃ S.Points,
      Coordinates N S φ ∧ (N.WeylCompatibility → ClassMap N S φ)

end Langlands.Endoscopy.MW
