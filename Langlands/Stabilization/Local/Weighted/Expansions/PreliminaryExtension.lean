import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityStatement

/-! # The preliminary group in the untwisting construction -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- The preliminary extension of III.2.3 with its map to the prescribed
adjoint group. The induced central torus allows arbitrary field-valued
adjoint twisting elements to lift to the preliminary group. -/
def PreliminaryExtensionStatement : Prop :=
  ∀ {k : Type u} [Field k] {G A : GroupScheme (Spec (CommRingCat.of k))}
    (m : G ⟶ A), IsQuasiSplit G → IsAdjointQuotient m →
    ∃ (H : GroupScheme (Spec (CommRingCat.of k)))
      (Z D : CommGroupScheme (Spec (CommRingCat.of k)))
      (i : G ⟶ H) (q : H ⟶ D.toGrp) (z : Z.toGrp ⟶ H) (π : H ⟶ A),
      IsQuasiSplit H ∧ IsInducedTorus Z ∧ IsTorus D.toGrp ∧
      IsClosedSubgroup i ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q ∧
      IsClosedSubgroup z ∧ IsCentral z ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) π ∧
      i ≫ π = m ∧ Surjective (z ≫ q).hom.hom.left ∧
      ∀ (K : Type u) [Field K] [Algebra k K],
        Function.Surjective (H.affinePointsTarget π (CommAlgCat.of k K))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PreliminaryExtensionStatement
