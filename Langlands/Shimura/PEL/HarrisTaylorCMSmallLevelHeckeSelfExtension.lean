import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisIsotypic
import Langlands.Shimura.DefiniteFormsBaseChange

/-! # Scalar extension of a tower to its own coefficient field -/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.LevelHecke

open Langlands.Cohomology (baseChangeRepresentation)

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {π : Representation R G V} {σ : Representation R G W}

/-- A representation equivalence restricts to a Hecke-linear equivalence on fixed vectors. -/
def fixedVectorsHeckeEquiv (e : π.Equiv σ) (H : Subgroup G) :
    fixedVectors π H ≃ₗ[LevelHeckeAlgebra R H] fixedVectors σ H where
  __ := (fixedVectorsEquiv e H).toEquiv
  map_add' := (fixedVectorsEquiv e H).map_add
  map_smul' := fixedVectorsMap_heckeAct e.toIntertwiningMap H H

/-- The left tensor unitor identifies fixed vectors after extension to the same ring,
compatibly with the Hecke algebra. -/
def fixedVectorsSelfExtensionHeckeEquiv (π : Representation R G V) (H : Subgroup G) :
    fixedVectors (baseChangeRepresentation R π) H ≃ₗ[LevelHeckeAlgebra R H] fixedVectors π H :=
  fixedVectorsHeckeEquiv (Representation.Equiv.mk (TensorProduct.lid R V)
    (fun g => LinearMap.ext (EquivariantForms.lid_baseChangeRepresentation π g))) H

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {F K : Type} [Field F] [Field K]
  (H : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} K) (Field.absoluteGaloisGroup F))
  (hH : IsLevelTrivial H)
  {V : Type*} [AddCommGroup V] [Module K V] (τ : Representation K σ.FiniteAdelicPoints V)

/-- Extending the tower to its own coefficient field preserves and reflects occurrence
in the level Hecke multiplicity space. -/
theorem nontrivial_towerHeckeMultiplicity_self_iff (U : σ.SmallLevelCategory) :
    Nontrivial (towerHeckeMultiplicity K H hH τ U).V ↔
      Nontrivial (fixedVectors τ (inverseOpposite U.obj).subgroup →ₗ[
        LevelHeckeAlgebra K (inverseOpposite U.obj).subgroup]
        fixedVectors (towerAction H hH).V.representation (inverseOpposite U.obj).subgroup) := by
  let J := (inverseOpposite U.obj).subgroup
  let e := fixedVectorsSelfExtensionHeckeEquiv (towerAction H hH).V.representation J
  let eHom :
      (fixedVectors τ J →ₗ[LevelHeckeAlgebra K J]
        fixedVectors (baseChangeRepresentation K (towerAction H hH).V.representation) J) ≃+
      (fixedVectors τ J →ₗ[LevelHeckeAlgebra K J]
        fixedVectors (towerAction H hH).V.representation J) :=
    LinearEquiv.arrowCongrAddEquiv
      (LinearEquiv.refl (LevelHeckeAlgebra K J) (fixedVectors τ J)) e
  exact eHom.toEquiv.nontrivial_congr

end Langlands.Shimura.SmallLevelGaloisTower
