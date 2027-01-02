import Langlands.Endoscopy.MW.ReverseEndoscopy
import Langlands.Endoscopy.MW.ProductSpaceTransport
import Langlands.Endoscopy.MW.CoordinateTransport

/-! # Equivariance of rational recovery and the test for fixing an embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data
attribute [local instance] geometricAffine
set_option maxHeartbeats 2000000

/-- Transport on the individual embedded Levis, including transfer of a
specified simultaneous realization to the same rational chart. -/
def DatumLevi.TransportsRecovery {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    (C : MatrixChart d ρ θ) {a : WeilCocycles d ρ}
    {E H : EndoscopicDatum C.L (C.matrixCocycle a)} (u : ComplexGL C.L.n)
    (t : DatumLevi E ≃ DatumLevi H) : Prop :=
  ∀ I : DatumLevi E, (t I).group = ConjAct.toConjAct (u, (1 : W)) • I.group ∧
    (I.HasPlacement C ↔ (t I).HasPlacement C) ∧ (I.RelevantIn C ↔ (t I).RelevantIn C) ∧
    ∀ (P : RationalLeviChart C) (x : ComplexGL C.L.n) (Y : I.Recovery C P x),
      (∃ Z : (t I).Recovery C P (x * u⁻¹), Y.spaces.SameComparison Z.spaces ∧
        Y.pair.IsEquivalence Z.pair 1) ∧
      ∀ (K : DatumLevi H) (Q : RationalLeviChart C) (y : ComplexGL C.L.n) (Z : K.Recovery C Q y),
        t I = K ↔ Y.pair.IsEquivalence Z.pair (y * u * x⁻¹)

/-- Equivalences act at the actual reference cocycle, and the permutation
action of automorphisms detects the stabilizer of each embedded index. -/
def RecoveryTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    (C : MatrixChart d ρ θ) (a : WeilCocycles d ρ) (E : EndoscopicDatum C.L (C.matrixCocycle a)),
    E.cocycle = C.matrixCocycle a →
    (∀ H : EndoscopicDatum C.L (C.matrixCocycle a), H.cocycle = C.matrixCocycle a →
      ∀ u, E.IsEquivalence H u →
        ∃! t : DatumLevi E ≃ DatumLevi H, DatumLevi.TransportsRecovery C u t) ∧
    ∃ r : E.aut →* Equiv.Perm (DatumLevi E), ∀ u : E.aut,
      DatumLevi.TransportsRecovery C u.val (r u) ∧
      ∀ (I : DatumLevi E) (P : RationalLeviChart C) (x : ComplexGL C.L.n) (Y : I.Recovery C P x),
        r u I = I ↔ x * u.val * x⁻¹ ∈ Y.pair.aut

end Langlands.Endoscopy.MW
