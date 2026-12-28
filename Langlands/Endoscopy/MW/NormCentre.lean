import Langlands.Endoscopy.MW.RootCentre
import Langlands.Endoscopy.MW.EndoscopicSpace
import Langlands.Endoscopy.TwistedTransferFactor.NormTransport

/-! # The central map and twisted space of a geometric norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor
universe u

attribute [local instance] SplitPinning.towerAffine

namespace NormCentre
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
  (N : NormChart α β)

/-- The two torus maps commute with transport up to conjugation.
No origins enter the square. -/
def CarriesTori (g : MulAut (rationalPoints G)) (h : MulAut (rationalPoints H)) : Prop :=
  ∃ (x : rationalPoints G) (y : rationalPoints H), ∀ t, ∃ s,
    g (N.sourceT t) = x⁻¹ * N.sourceT s * x ∧
    h (N.targetT (N.ξPoints t)) = y⁻¹ * N.targetT (N.ξPoints s) * y

/-- Translation by a central point on the source and by its image on the target. -/
def Translates (ξ : Subgroup.center (rationalPoints G) →* Subgroup.center (rationalPoints H)) : Prop :=
  ∀ z b a, N.Related ((ξ z).val * b) (z.val * a) ↔ N.Related b a

end NormCentre
open NormCentre

/-- From the integral root condition and transport of the norm torus square,
construct the central homomorphism and the induced endoscopic twisted space. -/
def NormCentreStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (β : baseChanged F k H ≅ baseChanged F k H)
    (N : NormChart ((baseChange (baseMap F k)).mapIso α) β),
    (∀ g h, CarriesDiagram N N g h → CarriesTori N g h) ∧
    (PullsRoots N.P N.Q (CommGroupScheme.groupHom N.ξ) →
    (∀ σ, CarriesTori N (rationalConjugate F k G σ) (rationalConjugate F k H σ)) →
    ∃! ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H),
      Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ ∧
      (∀ z, ξ (Subgroup.centerCongr (spaceTwist k α) z) = ξ z) ∧
      (∀ σ z, rationalConjugate F k H σ (ξ z).val =
        (ξ (Subgroup.centerCongr (rationalConjugate F k G σ) z)).val) ∧
      Translates N ξ ∧ ∃ S : EndoscopicSpace N.P α H, S.IsInduced ξ)

end Langlands.Endoscopy.MW
