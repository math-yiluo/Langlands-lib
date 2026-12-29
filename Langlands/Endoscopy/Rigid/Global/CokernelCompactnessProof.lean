import Langlands.Endoscopy.Rigid.Global.NormImageTransition
import Langlands.Endoscopy.Rigid.Global.TateTower
import Langlands.Endoscopy.Rigid.Global.LimOneReduction

/-! # Compactness of the degree-one cokernel system and surjectivity on derived limits -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois GaloisCohomology IntermediateField

universe u

namespace LevelFirst

variable {F : Type u} [Field F] [NumberField F]

private theorem splits (i : Index F) : i.field.fixingSubgroup ≤ i.level.subgroup :=
  (fixingSubgroup_fixedField_openNormalSubgroup i.level.subgroup).le

/-- The compact presentations over the level fields induce compatible group topologies. -/
theorem cokernelCompactness : CokernelCompactnessStatement.{u} := by
  intro F _ _ ι
  choose t ht using fun i : Index F => exists_coker_topology ι (splits i)
  let : ∀ i : Index F, TopologicalSpace (Coker ι i) := t
  refine ⟨t, fun i => (ht i).1, fun i => (ht i).2.1, fun i => (ht i).2.2.1, ?_⟩
  intro i j h
  let : Algebra i.field j.field :=
    (IntermediateField.inclusion (Index.TateTower.field_le h)).toAlgebra
  have : IsScalarTower F i.field j.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower i.field j.field (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CompactSpace (normImage ι j j.field) :=
    isCompact_iff_compactSpace.mp (isCompact_normImage ι (splits j))
  have : T2Space (Coker ι j) := (ht j).2.1
  have hq := Topology.IsQuotientMap.of_surjective_continuous
    (normC_surjective ι (splits j)) (ht j).2.2.2
  apply hq.continuous_iff.mpr
  have he : downC ι h ∘ normC ι (splits j) =
      normC ι (splits i) ∘ downNorm h (splits i) (splits j) :=
    funext fun f => (normC_downNorm h (splits i) (splits j) f).symm
  rw [he]
  exact (ht i).2.2.2.comp (continuous_downNorm ι h (splits i) (splits j))

end LevelFirst

/-- Surjectivity in the degree-one derived-limit comparison. -/
theorem limOneSurjectivity : LimOneSurjectivityStatement.{u} :=
  LevelFirst.surjectivity_of_compactness LevelFirst.cokernelCompactness

end Langlands.Endoscopy.Rigid.Global
