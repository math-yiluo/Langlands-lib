import Langlands.Endoscopy.Transfer.CentralizerNorm

/-! # The whole torus graph of a strongly regular matching pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace SpaceNorm
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
  (N : NormChart α β)

/-- Graph of the quotient of tori transported by the two conjugators. -/
def TorusGraph (x : rationalPoints G) (y : rationalPoints H)
    (a : rationalPoints G) (b : rationalPoints H) : Prop :=
  ∃ s, x * a * x⁻¹ = N.sourceT s ∧ y * b * y⁻¹ = N.targetT (N.ξPoints s)

end SpaceNorm
open SpaceNorm

/-- At a match with strongly regular source, any particular simultaneous
conjugators compute the full graph, even away from the stabilizer. -/
def RegularTorusGraphStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
    (N : NormChart α β), N.WeylCompatibility →
    ∀ (δ : rationalPoints H) (p : rationalPoints G), Nonempty (RegularModel α p) →
    ∀ t x y, (rationalTwist α).conj x (N.sourceT t * N.e) = p →
      (rationalTwist β).conj y (N.targetT (N.ξPoints t) * N.e') = δ →
      ∀ a b, Transfer.CentralizerNorm.Graph N δ p a b ↔ TorusGraph N x y a b

end Langlands.Endoscopy.MW
