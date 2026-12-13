import Langlands.GroupScheme.Torus.FiniteEtaleInduced

/-! # The unit group of the composite algebra on a field fibre -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u

namespace Langlands.GroupScheme.AffineWeil

variable (k : Type u) [Field k] (A R P : Type u) [CommRing A] [CommRing R] [CommRing P]
  [Algebra A k] [Algebra A R] [Algebra R P] [Algebra A P] [IsScalarTower A R P]
  [Module.Finite A R] [Module.Projective A R] [Module.Finite R P] [Module.Projective R P]
  [Module.Finite A P] [Module.Projective A P]
  {G : GroupScheme (Spec (CommRingCat.of R))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The composite restriction on a field fibre, in coordinates over the fibre algebra. -/
def weilUnitFibreIso (e : G ≅ WeilGm.groupScheme (CommRingCat.of R) P) :
    (GroupScheme.baseChange (Spec.algebraMap A k)).obj (groupScheme A R G) ≅
      WeilGm.groupScheme (CommRingCat.of k) (k ⊗[A] P) :=
  (GroupScheme.baseChange (Spec.algebraMap A k)).mapIso
    (mapIso A R e ≪≫ WeilGmTransitivity.iso A R P) ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of A) (CommRingCat.of k) P

/-- The comparison in commutative group schemes. -/
def commWeilUnitFibreIso [IsCommMonObj G.X]
    (e : G ≅ WeilGm.groupScheme (CommRingCat.of R) P) :
    (CommGroupScheme.baseChange (Spec.algebraMap A k)).obj (commGroupScheme A R G) ≅
      WeilGm.commGroupScheme (CommRingCat.of k) (k ⊗[A] P) :=
  CommGroupScheme.isoOfGroupIso (weilUnitFibreIso k A R P e)

end Langlands.GroupScheme.AffineWeil
