import Langlands.Endoscopy.Nonstandard.UnitTransfer
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Uniform nonstandard Lie transfer for derived covers of closed subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

attribute [local instance] pointTopology pointMeasurable

/-- The rank bound of §4.10 can be imposed on the ambient group `H` alone
in §4.11(f). The first member of the pair is the simply connected cover of
the derived group of a closed subgroup `C` of `H`. -/
def DerivedCoverUnitStatement : Prop :=
  NonstandardUnitStatement →
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {H C D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (i : C ⟶ H) (d : D ⟶ C)
    {A B : DiagramPinned F K} (π : A.group ⟶ D) (T : Triple A B),
    IsClosedSubgroup i → IsSimplyConnectedDerivedCover d π →
    splitRank ((GroupScheme.baseChange (algebraBaseMap F K)).obj H) ≤ (n : ℕ∞) →
    N < ringChar (LocalField.ResidueField F) →
    (∀ j, 0 < T.b j ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b j)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          T.toLeviTriple.Matches dg dh f h

end Langlands.Endoscopy.Nonstandard
