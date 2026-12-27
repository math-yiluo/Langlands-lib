import Langlands.Endoscopy.MW.CentralProduct
import Langlands.Endoscopy.MW.CentreGalois

/-! # The endoscopic twisted space on geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (p : SplitPinning (baseChanged F k G)) (α : G ≅ G)
  (H : GroupScheme (Spec (CommRingCat.of F)))

/-- Group of geometric points using the indicated coefficient extension. -/
abbrev SpaceGroup (k : Type u) [Field k] [Algebra F k]
    (H : GroupScheme (Spec (CommRingCat.of F))) := rationalPoints (baseChanged F k H)

abbrev spaceTwist (k : Type u) [Field k] [Algebra F k] (α : G ≅ G) :=
  rationalPoints.mapEquiv ((baseChange (baseMap F k)).mapIso α)

/-- A model over the geometric field. `IsInduced` specifies the actions
and the central homomorphism of the contracted product. -/
structure EndoscopicSpace where
  centreMap : Coinvariants (spaceTwist k α) →* Subgroup.center (SpaceGroup k H)
  origins : TwistedSpace (Coinvariants (spaceTwist k α)) (GeometricCentre p α)
  galois : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α)
  space : TwistedSpace (SpaceGroup k H) (CentralProduct.Space origins centreMap)
  descent : (k ≃ₐ[F] k) →* Equiv.Perm (CentralProduct.Space origins centreMap)

namespace EndoscopicSpace
variable {p α H} (S : EndoscopicSpace p α H)

abbrev Points := CentralProduct.Space S.origins S.centreMap

def pair := CentralProduct.pair S.origins S.centreMap

/-- Galois-fixed points, possibly empty. -/
abbrev Fixed := {x : S.Points // ∀ σ, S.descent σ x = x}

/-- Compatibility with the original central translations, corrected Galois
permutations of the twisted centre and the two actions of the target. -/
def IsInduced (ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)) : Prop :=
  (∀ z : Subgroup.center (SpaceGroup k G), S.centreMap z = ξ z) ∧
  (∀ (z : Subgroup.center (SpaceGroup k G))
      (x : Origins p ((baseChange (baseMap F k)).mapIso α)),
    ∃ y : Origins p ((baseChange (baseMap F k)).mapIso α),
      y.val = z.val * x.val ∧ S.origins.left z (classOf x) = classOf y) ∧
  ActsOnCentre p α S.galois ∧ CentralProduct.Multiplies S.origins S.centreMap S.space ∧
  (∀ g e, S.space.ad (S.pair g e) = MulAut.conj g) ∧
  (∀ σ g e, S.descent σ (S.pair g e) = S.pair (rationalConjugate F k H σ g) (S.galois σ e)) ∧
  (∀ σ g x, S.descent σ (S.space.left g x) =
      S.space.left (rationalConjugate F k H σ g) (S.descent σ x) ∧
    S.descent σ (S.space.right x g) = S.space.right (S.descent σ x) (rationalConjugate F k H σ g)) ∧
  ∀ g e, (∀ σ, S.descent σ (S.pair g e) = S.pair g e) ↔
    ∀ σ, rationalConjugate F k H σ g * (S.centreMap ((S.origins.chart e).symm (S.galois σ e))).val = g

end EndoscopicSpace

/-- Extend the actual twisted centre along an equivariant central homomorphism
constant on the twist orbits. -/
def EndoscopicSpaceStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : SplitPinning (baseChanged F k G)) (α : G ≅ G)
    (H : GroupScheme (Spec (CommRingCat.of F)))
    (ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)),
    (∀ z, ξ (Subgroup.centerCongr (spaceTwist k α) z) = ξ z) →
    (∀ σ z, rationalConjugate F k H σ (ξ z).val =
      (ξ (Subgroup.centerCongr (rationalConjugate F k G σ) z)).val) →
    ∃ S : EndoscopicSpace p α H, S.IsInduced ξ

end Langlands.Endoscopy.MW
