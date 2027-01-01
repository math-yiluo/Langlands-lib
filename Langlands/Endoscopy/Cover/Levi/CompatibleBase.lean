import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.Cover.RootChiParameter

/-! # Compatible bases for a twisted Levi and its ambient group -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

/-- The simple roots of the first base are simple in the second, as characters
of their common torus. The two index types need not be related. -/
def IsLeviCompatibleBase {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} {J : Type w}
    (P : SplitPairing F K S I) (R : SplitPairing F K S J) (a : P.Base) (b : R.Base) : Prop :=
  P.root '' a.support ⊆ R.root '' b.support

/-- Extension of bases and the sign property of Lemma 6.1.1(4). -/
def LeviCompatibleBaseStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
    ∀ (I : Type v) (J : Type w) [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced],
      IsSplitPairingOf j P → IsSplitPairingOf (j ≫ i) R →
      ∀ a : P.Base, (∃ b : R.Base, IsLeviCompatibleBase P R a b) ∧
        ∀ b : R.Base, IsLeviCompatibleBase P R a b →
          (∀ α ∈ rootFinset K j, basePositive R b α ↔ basePositive P a α) ∧
          ∀ α ∈ leviComplement K i j, ∀ w ∈ leviWeylGroup K hj,
            w α ∈ leviComplement K i j ∧ (basePositive R b (w α) ↔ basePositive R b α)

end Langlands.Endoscopy.Cover
