import Langlands.Ngo.EndoscopicKottwitz
import Langlands.Ngo.Ordinary

/-! # Inertia on transferred geometric cameral lifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard LocalGalois.Separable
universe u i y

attribute [local instance] OrdinaryPair.field OrdinaryPair.valuation OrdinaryPair.baseField
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra finite_weylGroup

/-- The geometric generic point over the algebraic unramified integers. -/
def unramifiedGenericPoint (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    (Over.map (Spec.algebraMap ↥𝒪[F] F)).obj (Over.mk (algebraBaseMap F (SeparableClosure F))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (integerToFixedField F))) :=
  Over.homMk (Spec.algebraMap (inertiaFixedField F) (SeparableClosure F) ≫
    Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F)) (by
      change (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom (integerToFixedField F)) =
        algebraBaseMap F (SeparableClosure F) ≫ Spec.algebraMap ↥𝒪[F] F
      unfold Spec.algebraMap algebraBaseMap
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => (IsScalarTower.algebraMap_apply F (inertiaFixedField F)
        (SeparableClosure F) (x : F)).symm)

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

/-- Endoscopic frame over the separable closure used for the geometric Kottwitz map. -/
abbrev GeometricLift := Cameral.Frame P.B P.E.overH
  (parameter P.c (Over.mk (algebraBaseMap P.F (SeparableClosure P.F))))

/-- Transfer a geometric lift using its frame of the common reduction. -/
def geometricTransfer (p : P.GeometricLift) : Cameral.Frame P.A P.d.overG
    (parameter (P.c ≫ P.ν) (Over.mk (algebraBaseMap P.F (SeparableClosure P.F)))) :=
  p.transfer P.framed (Category.assoc _ _ _)

/-- A geometric lattice chart at a transferred lift. -/
abbrev GeometricChart (p : P.GeometricLift) :=
  P.J.LatticeChart (algebraBaseMap P.F (SeparableClosure P.F))
    (P.geometricTransfer p).outer.s (P.geometricTransfer p).toLift

end OrdinaryPair

/-- The reducing frame extends to the unramified integers, and inertia in
every transferred chart acts by endoscopic Weyl elements. -/
def OrdinaryInertiaStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, Function.Surjective (P.d.P.F.map (unramifiedGenericPoint P.F).op) ∧
    Nonempty P.GeometricLift ∧ ∀ p : P.GeometricLift, Nonempty (P.GeometricChart p) ∧
      ∀ C : P.GeometricChart p, HasEndoscopicInertia (J := P.J.group) P.D C.cochar P.d.κ

end Langlands.Ngo
