import Langlands.AbelianScheme.NeronModelBaseChangeSpecialization
import Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChange
import Langlands.Galois.Local.InertiaFixedFieldStrictTrait

/-! # Néron models over the strict trait of the inertia fixed field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.LocalGalois.SepClosed

namespace Langlands.AbelianScheme.NeronModel

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "V" => 𝒪[K]

local instance inertiaNeronModelDVR : IsDiscreteValuationRing W :=
  (inertiaFixedFieldStrictTrait K Ω).1

local instance inertiaNeronModelTower : IsScalarTower V W E :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Pull back a Néron model to the strict trait of the inertia fixed field. -/
def inertiaFixedFieldBaseChange
    {A : AbelianScheme (Spec (.of K))} (N : NeronModel V K A) :
    NeronModel W E ((AbelianScheme.baseChange (Spec.algebraMap K E)).obj A) where
  group := (CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group
  property := by
    obtain ⟨_, _, hres, hmax⟩ := inertiaFixedFieldStrictTrait K Ω
    let : IsAlgClosure 𝓀[K] (ResidueField W) := hres
    exact neronModelRamificationIndexOneBaseChange V K W E hmax inferInstance A N
  genericIso :=
    (CommGroupScheme.baseChange (Spec.algebraMap K E)).mapIso N.genericIso ≪≫
      (GeometricSemiabelianDescent.commBaseChangeCompIso _ _ N.group).symm ≪≫
      GeometricSemiabelianDescent.commBaseChangeEqIso
        (NeronBaseChange.genericSquare V K W E).symm N.group ≪≫
      GeometricSemiabelianDescent.commBaseChangeCompIso _ _ N.group

end Langlands.AbelianScheme.NeronModel
