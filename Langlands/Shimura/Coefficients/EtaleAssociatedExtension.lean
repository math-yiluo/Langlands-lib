import Langlands.Shimura.Coefficients.EtaleInverseImageVaryingSystem
import Langlands.Shimura.Coefficients.EtaleCoverComparisonProof
import Langlands.Shimura.Coefficients.TorsorSectionSplittingProof
import Langlands.Shimura.Coefficients.TrivializationFromSplitting
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Shimura.Coefficients.AssociatedComplex

/-! # Associated sheaves of torsors extended along a morphism

For a finite geometric torsor `T` on a scheme `𝒳` and a morphism `j : X ⟶ 𝒳`, a morphism of
torsors `P ⟶ j^* T` identifies the inverse image along `j` of the sheaf associated to `T` and a
module representation `M` with the sheaf associated to `P` and `M`. The associated sheaf is
finite locally constant when `M` is finite, and it is killed by every integer killing `M`.
-/

noncomputable section

universe u

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Torsion

variable {C : Type*} [Category C] [HasBinaryProducts C] (J : GrothendieckTopology C)
variable {R : Type u} [CommRing R]

variable {G : Type u} [Group G] (Y : Action C G)

/-- An integer killing the coefficient sheaf kills the associated invariant sheaf. -/
theorem associated_nsmul_id_eq_zero (F : Action (Sheaf J (ModuleCat.{u} R)) G) (N : ℕ)
    (hN : N • 𝟙 F.V = 0) : N • 𝟙 (associated J Y F) = 0 := by
  rw [← cancel_mono (inclusion J Y F), Preadditive.nsmul_comp, Category.id_comp,
    zero_comp]
  have h : (productSheaf J Y.V).map (N • 𝟙 F.V) = N • 𝟙 _ := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [← Category.comp_id (inclusion J Y F), ← Preadditive.comp_nsmul, ← h, hN,
    Functor.map_zero, comp_zero]

end Torsion

section Etale

variable {X : Scheme.{u}} {G : Type u} [Group G] {R : Type u} [CommRing R]

/-- An integer killing a module representation kills its associated small-étale sheaf. -/
theorem etaleAssociated_nsmul_id_eq_zero (Y : Action X.Etale G)
    (M : Action (ModuleCat.{u} R) G) (N : ℕ) (hN : N • 𝟙 M.V = 0) :
    N • 𝟙 ((etaleAssociatedFunctor X Y).obj M) = 0 :=
  associated_nsmul_id_eq_zero _ Y _ N (by
    change N • 𝟙 ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M.V) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hN, Functor.map_zero])

/-- The sheaf associated to a finite geometric torsor and a finite module representation is
finite locally constant: on the torsor it becomes the constant sheaf of the module. -/
theorem etaleAssociated_isFiniteLocallyConstant (Y : Action X.Etale G)
    (hY : IsFiniteGeometricTorsor X Y) (M : Action (ModuleCat.{u} R) G) [Finite M.V] :
    IsFiniteLocallyConstantEtaleSheaf ((etaleAssociatedFunctor X Y).obj M) :=
  isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso Y.V hY.2.2.1 M.V
    ((constantAssociatedTrivializationOfSplitting X.smallEtaleTopology Y
      (etaleTorsorSectionSplitting X _ Y hY R)).app M)

variable {𝒳 : Scheme.{u}} (j : X ⟶ 𝒳) (R)

/-- A morphism of actions, viewed as a morphism into the restriction of its target along the
identity of the deck group. -/
def resIdHom {Y Z : Action X.Etale G} (a : Z ⟶ Y) :
    Z ⟶ (Action.res X.Etale (MonoidHom.id G)).obj Y where
  hom := a.hom
  comm g := a.comm g

/-- A morphism of finite geometric torsors `P ⟶ j^* T` identifies the inverse image of the
sheaf associated to `T` with the sheaf associated to `P`, for the same representation. -/
def etaleAssociatedInverseImageIso (T : Action 𝒳.Etale G) (hT : IsFiniteGeometricTorsor 𝒳 T)
    (P : Action X.Etale G) (hP : IsFiniteGeometricTorsor X P)
    (a : P ⟶ (etaleTorsorPullbackFunctor j G).obj T) (M : Action (ModuleCat.{u} R) G) :
    (inverseImage j R).obj ((etaleAssociatedFunctor 𝒳 T).obj M) ≅
      (etaleAssociatedFunctor X P).obj M :=
  haveI : IsIso (etaleCrossCoverMap X (MonoidHom.id G) (resIdHom a)
      (𝟙 ((Action.res (ModuleCat.{u} R) (MonoidHom.id G)).obj M))) :=
    etaleAssociatedCoverComparison X G G ((etaleTorsorPullbackFunctor j G).obj T) P
      (IsFiniteGeometricTorsor.pullback j T hT) hP (MonoidHom.id G) (resIdHom a) R M
  (inverseImageConstantAssociatedIso j R T hT).app M ≪≫ asIso (etaleCrossCoverMap X
    (MonoidHom.id G) (resIdHom a) (𝟙 ((Action.res (ModuleCat.{u} R) (MonoidHom.id G)).obj M)))

end Etale

end Langlands.Shimura.Coefficients
