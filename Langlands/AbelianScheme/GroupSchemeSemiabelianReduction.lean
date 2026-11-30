import Langlands.AbelianScheme.PotentialSemistableReductionStatement

/-! # Geometric semiabelian reduction of a commutative group scheme over a local ring -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands

/-- A commutative group scheme `G` over the spectrum of a local ring `V` has geometric
semiabelian reduction if the identity component of its fibre over the algebraic closure of
the residue field of `V` is an extension of an abelian variety by a split torus
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.4, definition of semi-abelian reduction,
read on the geometric special fibre). For the group of a Néron model this is
`Langlands.AbelianScheme.NeronModel.HasGeometricSemiabelianReduction`. -/
def CommGroupScheme.HasGeometricSemiabelianReduction {V : Type u} [CommRing V] [IsLocalRing V]
    (G : CommGroupScheme (Spec (CommRingCat.of V))) : Prop :=
  ∃ (J : CommGroupScheme (Spec (CommRingCat.of
        (AlgebraicClosure (IsLocalRing.ResidueField V)))))
    (i : J ⟶ (CommGroupScheme.baseChange (AbelianScheme.geometricSpecialPoint V)).obj G),
    IsRelativeIdentityComponent
        ((CommGroupScheme.baseChange (AbelianScheme.geometricSpecialPoint V)).obj G).toGrp
        (CommGroupScheme.groupHom i) ∧
      Nonempty (AbelianScheme.SplitSemiabelianPresentation J)

/-- A Néron model has geometric semiabelian reduction exactly when its group does. -/
theorem AbelianScheme.NeronModel.hasGeometricSemiabelianReduction_iff {V K : Type u}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] {B : AbelianScheme (Spec (CommRingCat.of K))}
    (N : AbelianScheme.NeronModel V K B) :
    N.HasGeometricSemiabelianReduction ↔ N.group.HasGeometricSemiabelianReduction :=
  Iff.rfl

end Langlands
