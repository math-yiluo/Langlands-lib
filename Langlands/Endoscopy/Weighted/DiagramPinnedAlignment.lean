import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.GaloisPointRational

/-! # The correcting element in the Levi of a diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- In the inner class of an isomorphism there is a unique pinned map.
If the isomorphism carries one dominant cocharacter to another, the
correcting element on the source centralizes that cocharacter. -/
def DiagramPinnedAlignmentStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {D E : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom D.X.hom] [IsAffineHom E.X.hom]
    (p : SplitPinning D) (q : SplitPinning E) (ψ : D ≅ E),
    ∃ (s : p.Iso q) (x : rationalPoints D),
      s.groupIso = D.innerIso x ≪≫ ψ ∧
      (∀ (r : p.Iso q) (y : rationalPoints D),
        r.groupIso = D.innerIso y ≪≫ ψ → r.groupIso = s.groupIso) ∧
      ∀ (ν : cocharacterLattice p.torus) (ν' : cocharacterLattice q.torus),
        (∀ i ∈ p.base.support, 0 ≤ p.rootDatum.root' i ν) →
        (∀ i ∈ q.base.support, 0 ≤ q.rootDatum.root' i ν') →
        let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
        χ ≫ ψ.hom = CommGroupScheme.groupHom ν' ≫ q.inclusion →
        χ ≫ (D.innerIso x).hom = χ ∧ ν ≫ s.torusIso.hom = ν'


end Langlands.Endoscopy.Weighted
