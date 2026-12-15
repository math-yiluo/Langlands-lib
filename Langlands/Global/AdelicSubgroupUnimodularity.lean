import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicGroupProduct
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Unimodularity of subgroups specified by local conditions -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Global

/-- A closed subgroup cut out by independent conditions on the joint infinite
factor and each finite factor inherits unimodularity from those subgroups. -/
def AdelicSubgroupUnimodularity : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (C : Subgroup (AdelicGroupPoints k G)) (R : Subgroup (InfiniteAdelicGroupPoints k G))
    (D : ∀ v : FinitePlace k, Subgroup (PlaceGroupPoints k G (.inr v)))
    (hC : IsClosed (C : Set (AdelicGroupPoints k G)))
    (hR : IsClosed (R : Set (InfiniteAdelicGroupPoints k G)))
    (hD : ∀ v, IsClosed (D v : Set (PlaceGroupPoints k G (.inr v)))),
    (∀ x, x ∈ C ↔ infinite k G x ∈ R ∧ ∀ v, atPlace k G (.inr v) x ∈ D v) →
    letI : LocallyCompactSpace C := hC.locallyCompactSpace
    letI : LocallyCompactSpace R := hR.locallyCompactSpace
    letI : ∀ v, LocallyCompactSpace (D v) := fun v => (hD v).locallyCompactSpace
    (∀ z : R, modularCharacter z = 1) →
    (∀ v, ∀ z : D v, modularCharacter z = 1) → ∀ z : C, modularCharacter z = 1

end Langlands.Global
