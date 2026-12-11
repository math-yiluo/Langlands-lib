import Langlands.BaseChange.Unitary.FrobeniusLinearEmbedding

/-! # The base field inside the completed maximal unramified extension -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section BaseField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- The canonical map on integers extends to a Frobenius-fixed field homomorphism. -/
theorem exists_completedBaseFieldMap :
    ∃ f : F →+* FractionRing (Integers F),
      (∀ x : baseIntegers F, f x = completedBaseIntegerMap F x) ∧
      ∀ x, fractionArithmeticFrobenius F (f x) = f x := by
  obtain ⟨c, T, -, hT⟩ := exists_linearFrobeniusFieldEmbedding F F continuous_id
    (fun _ => rfl) 1 one_pos (Module.finrank_self F)
  refine ⟨T.fieldMap, hT, fun x => ?_⟩
  rw [T.map_frobenius]
  exact congrArg T.fieldMap (c.commutes x)

/-- The base field embedded in the fraction field of the completed unramified integers,
extending the canonical map of integers. -/
def completedBaseFieldMap : F →+* FractionRing (Integers F) :=
  (exists_completedBaseFieldMap F).choose

theorem completedBaseFieldMap_baseIntegers (x : baseIntegers F) :
    completedBaseFieldMap F x = completedBaseIntegerMap F x :=
  (exists_completedBaseFieldMap F).choose_spec.1 x

theorem fractionArithmeticFrobenius_completedBaseFieldMap (x : F) :
    fractionArithmeticFrobenius F (completedBaseFieldMap F x) = completedBaseFieldMap F x :=
  (exists_completedBaseFieldMap F).choose_spec.2 x

theorem fractionArithmeticFrobenius_pow_completedBaseFieldMap (m : ℕ) (x : F) :
    (fractionArithmeticFrobenius F ^ m) (completedBaseFieldMap F x) =
      completedBaseFieldMap F x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    change (fractionArithmeticFrobenius F ^ m)
      (fractionArithmeticFrobenius F (completedBaseFieldMap F x)) = _
    rw [fractionArithmeticFrobenius_completedBaseFieldMap, ih]

/-- A field homomorphism out of the base field that is the canonical map on integers is
the completed base field map. -/
theorem eq_completedBaseFieldMap (f : F →+* FractionRing (Integers F))
    (h : ∀ x : baseIntegers F, f x = completedBaseIntegerMap F x) (x : F) :
    f x = completedBaseFieldMap F x := by
  obtain ⟨hDom, -⟩ := fixedPoints_arithmeticFrobenius_pow F
  let := hDom
  exact ringHom_eq_of_baseIntegers F f (completedBaseFieldMap F) (fun y => (h y).trans
    (completedBaseFieldMap_baseIntegers F y).symm) x

/-- A Frobenius embedding of a finite extension that is the canonical map on the integers of
the base field restricts to the completed base field map. -/
theorem FrobeniusFieldEmbedding.fieldMap_algebraMap {B : Type*} [Field B] [ValuativeRel B]
    [TopologicalSpace B] [Algebra F B] {m : ℕ} {c : B ≃+* B}
    (T : FrobeniusFieldEmbedding F B m c)
    (hT : ∀ x : baseIntegers F, T.fieldMap (algebraMap F B x) = completedBaseIntegerMap F x)
    (x : F) : T.fieldMap (algebraMap F B x) = completedBaseFieldMap F x :=
  eq_completedBaseFieldMap F (T.fieldMap.comp (algebraMap F B)) hT x

/-- The completed base field map is a topological embedding for the valuative topology of the
fraction field. -/
theorem isEmbedding_completedBaseFieldMap [IsDomain (Integers F)]
    [IsDiscreteValuationRing (Integers F)] :
    letI := frobeniusCompletionTopology F
    Topology.IsEmbedding (completedBaseFieldMap F) := by
  let := frobeniusCompletionTopology F
  obtain ⟨c, T, -, hT⟩ := exists_linearFrobeniusFieldEmbedding F F continuous_id
    (fun _ => rfl) 1 one_pos (Module.finrank_self F)
  have h : (T.fieldMap : F → FractionRing (Integers F)) = completedBaseFieldMap F :=
    funext fun x => FrobeniusFieldEmbedding.fieldMap_algebraMap F T hT x
  rw [← h]
  exact T.isEmbedding

end BaseField

end Langlands.BaseChange.Unitary
