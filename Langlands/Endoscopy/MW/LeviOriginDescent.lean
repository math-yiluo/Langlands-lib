import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.MW.SpaceNorm

/-! # The descent translations of aligned endoscopic origins -/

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

/-- The action on geometric points of a homomorphism defined over the base. -/
abbrev geomMap (i : J ⟶ H) := rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map i)

/-- Compare a Levi origin with the chosen ambient origin, including the
inner corrections of the two Galois actions modulo the ambient torus. -/
def AlignedOrigins (L : Inclusion α β) (i : J ⟶ H)
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup J)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (e : Origins n.P (geometricTwist β)) (E : Origins N.P (geometricTwist α)) : Prop :=
  E.val = N.e ∧
  ∃ (x : rationalPoints (geometricGroup G)) (s : rationalPoints n.P.torus.toGrp → rationalPoints N.P.torus.toGrp),
    L.geometric e.val = (rationalTwist (geometricTwist α)).conj x E.val ∧
    (∀ t, L.linear (n.sourceT t) = x⁻¹ * N.sourceT (s t) * x) ∧
    (∀ t, geomMap i (n.targetT (n.ξPoints t)) = N.targetT (N.ξPoints (s t))) ∧
    ∀ σ : Gal(AlgebraicClosure F/F), ∃ v w u,
      IsCorrection n.P σ v ∧ IsCorrection N.P σ w ∧
      x * L.linear v = N.sourceT u * w * rationalConjugate F (AlgebraicClosure F) G σ x

end LeviNorm
open LeviNorm

/-- In coordinates at aligned origins the translations in the two descent
actions are related by the prescribed target homomorphism. -/
def LeviOriginDescentStatement : Prop :=
  ∀ {F : Type} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : Inclusion α β) (i : J ⟶ H)
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup J)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P β J) (T : EndoscopicSpace N.P α H)
    (e : Origins n.P (geometricTwist β)) (E : Origins N.P (geometricTwist α)) {ξ Ξ},
    AlignedOrigins L i n N e E → S.IsInduced ξ → T.IsInduced Ξ →
    Independent n S → Independent N T →
    ∀ σ : Gal(AlgebraicClosure F/F),
      let g := rationalConjugate F (AlgebraicClosure F)
      ∃ z : rationalPoints (geometricGroup J),
        (∀ a, S.descent σ (S.pair a (classOf e)) = S.pair (g J σ a * z) (classOf e)) ∧
        ∀ a, T.descent σ (T.pair a (classOf E)) = T.pair (g H σ a * geomMap i z) (classOf E)

end Langlands.Endoscopy.MW
