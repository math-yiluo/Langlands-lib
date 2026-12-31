import Langlands.Endoscopy.MW.LeviOriginDescent

/-! # Embedding one endoscopic twisted space into another -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre SimultaneousTransfer SpaceNorm

attribute [local instance] SplitPinning.towerAffine

namespace LeviNorm

variable {F : Type} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {α : G ≅ G} {β : M ≅ M}

/-- A map over the specified group inclusion, respecting the geometric
bitorsor actions, descent, fixed points and the norm correspondence. -/
def EmbedsSpace (L : Inclusion α β) (i : J ⟶ H)
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup J)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P β J) (T : EndoscopicSpace N.P α H) (f : S.Points → T.Points) : Prop :=
  Function.Injective f ∧
  (∀ g b, f (S.space.left g b) = T.space.left (geomMap i g) (f b) ∧
    f (S.space.right b g) = T.space.right (f b) (geomMap i g) ∧
    f (S.space.conj g b) = T.space.conj (geomMap i g) (f b)) ∧
  (∀ σ b, f (S.descent σ b) = T.descent σ (f b)) ∧
  (∀ b, (∀ σ, S.descent σ b = b) ↔ ∀ σ, T.descent σ (f b) = f b) ∧
  ∀ b a, a ∈ image n S b → L.geometric a ∈ image N T (f b)

end LeviNorm
open LeviNorm

/-- The inclusion in aligned coordinates is an equivariant embedding of
twisted spaces compatible with the whole geometric correspondence. -/
def LeviSpaceEmbeddingStatement : Prop :=
  ∀ {F : Type} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : Inclusion α β) (i : J ⟶ H)
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup J)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P β J) (T : EndoscopicSpace N.P α H)
    (e : Origins n.P (geometricTwist β)) (E : Origins N.P (geometricTwist α)) {ξ Ξ},
    AlignedOrigins L i n N e E → S.IsInduced ξ → T.IsInduced Ξ →
    Independent n S → Independent N T →
    IsClosedSubgroup i →
    ∃! f : S.Points → T.Points,
      (∀ g, f (S.pair g (classOf e)) = T.pair (geomMap i g) (classOf E)) ∧
      EmbedsSpace L i n N S T f

end Langlands.Endoscopy.MW
