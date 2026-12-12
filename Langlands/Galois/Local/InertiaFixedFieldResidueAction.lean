import Langlands.Galois.Local.InertiaFixedFieldStrictTrait
import Langlands.Galois.Local.ResidueProjectionResidueField

/-! # Galois action on the integers of the inertia fixed field -/

noncomputable section

open IsLocalRing ValuativeRel

universe u

namespace Langlands.LocalGalois.SepClosed

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω

local instance inertiaResidueActionNormedField : NontriviallyNormedField K := localNormedField K
local instance inertiaResidueActionUltrametric : IsUltrametricDist K := localNormedField_ultrametric K
local instance inertiaResidueActionComplete : CompleteSpace K := localNormedField_complete K

local instance inertiaResidueActionGalois : IsGalois K E := by
  apply (InfiniteGalois.normal_iff_isGalois E).mp
  rw [absoluteInertiaFixedField_fixingSubgroup]
  infer_instance

/-- Restriction of an absolute Galois automorphism to the integers of the inertia fixed
field, fixing the base integers. -/
def inertiaFixedFieldIntegerAut (σ : Gal(Ω/K)) : W ≃ₐ[𝒪[K]] W where
  __ := (integerAut K E (σ.restrictNormal E)).toRingEquiv
  commutes' x := Subtype.ext ((σ.restrictNormal E).commutes (x : K))

theorem inertiaFixedFieldIntegerAut_apply (σ : Gal(Ω/K)) (x : W) :
    algebraMap E Ω (inertiaFixedFieldIntegerAut K Ω σ x : E) =
      σ (algebraMap E Ω (x : E)) :=
  σ.restrictNormal_commutes E (x : E)

/-- Reduce the integers of the inertia fixed field in the residue closure of the base. -/
def inertiaFixedFieldGeometricResidueMap : W →+* AlgebraicClosure 𝓀[K] :=
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  (residueClosureEquiv K Ω).toRingHom.comp
    ((residue (closureIntegers K Ω)).comp (integerInclusion K Ω E).toRingHom)

theorem inertiaFixedFieldGeometricResidueMap_base :
    (inertiaFixedFieldGeometricResidueMap K Ω).comp (algebraMap 𝒪[K] W) =
      (algebraMap 𝓀[K] (AlgebraicClosure 𝓀[K])).comp (residue 𝒪[K]) := by
  exact RingHom.ext (residueClosureEquiv_residue_integerMap K Ω)

/-- Reduction of the restricted Galois action equals the absolute residue action. -/
theorem inertiaFixedFieldGeometricResidueMap_integerAut (σ : Gal(Ω/K)) :
    letI : IsSepClosed Ω := IsSepClosure.sep_closed K
    (inertiaFixedFieldGeometricResidueMap K Ω).comp
        (inertiaFixedFieldIntegerAut K Ω σ).toRingHom =
      (absoluteResidueHom K Ω σ).toRingHom.comp
        (inertiaFixedFieldGeometricResidueMap K Ω) := by
  let : IsSepClosed Ω := IsSepClosure.sep_closed K
  ext x
  let e := residueClosureEquiv K Ω
  let z := integerInclusion K Ω E x
  change e (residue _ (integerInclusion K Ω E (inertiaFixedFieldIntegerAut K Ω σ x))) =
    e (residueHom K Ω σ (e.symm (e (residue _ z))))
  rw [e.symm_apply_apply, residueHom_apply]
  congr 2
  exact Subtype.ext (inertiaFixedFieldIntegerAut_apply K Ω σ x)

end Langlands.LocalGalois.SepClosed
