import Langlands.Endoscopy.MW.AdaptedPinning

/-! # The two star actions for an adapted pair of pinnings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.MW

attribute [local instance] starActionBaseChangeAffine

/-- Agreement on both lattices of the common torus and on Levi roots. -/
def AdaptedPinning.Matches {F K : Type} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom] (p : AdaptedPinning K A)
    (g : p.pin.rootDatum.Aut) (m : p.datum.Aut) : Prop :=
  g.weightEquiv = m.weightEquiv ∧ g.coweightEquiv = m.coweightEquiv ∧
    ∀ r, g.indexEquiv (p.embedding.index r) = p.embedding.index (m.indexEquiv r)

/-- Compatibility of the two star actions at one field automorphism. -/
abbrev AdaptedPinning.StarCompatibleAt {F K : Type} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning K A) (σ : K ≃ₐ[F] K) : Prop :=
  p.Matches (p.pin.starAction σ).val (p.levi.starAction σ).val ∧
    (p.pin.starAction σ).val.coweightEquiv p.ν = p.ν

/-- The based Galois action for the ambient group agrees with the Levi action
on the common torus and fixes the defining cocharacter. -/
def AdaptedStarStatement : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning K A) (σ : K ≃ₐ[F] K), p.StarCompatibleAt σ

end Langlands.Endoscopy.MW
