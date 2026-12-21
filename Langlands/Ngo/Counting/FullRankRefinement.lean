import Langlands.Ngo.Counting.LatticeTransition

/-! # Refining both quotients by a full-rank subgroup of geometric points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- A Frobenius-stable subgroup of full rank in the geometric lattice gives
finite type group and orbit quotients with compatible finite étale maps.
Full rank means that some positive power of each lattice element belongs
to the subgroup. -/
def FullRankRefinementStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
    (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp), IsGroupQuotient L q →
    ∀ (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
      HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
      ∀ A : Subgroup (geometricPoints k G), A ≤ L.points →
        A.map (geometricFrobeniusOnPoints k G.toGrp).toMonoidHom = A →
        (∀ g ∈ L.points, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ A) →
        ∃ L' : DiscreteSubgroup k G,
          L'.points = A ∧ (L'.points.subgroupOf L.points).FiniteIndex ∧
          ∃ (Q' : CommGroupScheme (Spec (.of k))) (q' : G.toGrp ⟶ Q'.toGrp)
            (f : Q'.toGrp ⟶ Q.toGrp) (Y' : Over (Spec (.of k))) (π' : X ⟶ Y')
            (r : Y' ⟶ Y) (b' : SchemeAction Q'.toGrp Y'),
            LocallyOfFiniteType Q'.X.hom ∧ QuasiCompact Q'.X.hom ∧ IsGroupQuotient L' q' ∧
            q' ≫ f = q ∧ IsFinite f.hom.hom.left ∧ Etale f.hom.hom.left ∧
            Surjective f.hom.hom.left ∧
            LocallyOfFiniteType Y'.hom ∧ QuasiCompact Y'.hom ∧ IsOrbitQuotient L' a π' ∧
            π' ≫ r = π ∧ IsFinite r.left ∧ (IsSeparated Y.hom → IsSeparated Y'.hom) ∧
            IsActionMap a b' q' π' ∧ IsKernelTorsor b' f r ∧
            ∀ b : SchemeAction Q.toGrp Y, IsActionMap a b q π → IsActionMap b' b f r

end Langlands.Ngo.Counting
