import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.ReductiveAdjointJordanDecomposition
import Langlands.Algebra.ReductiveLieEquivFixedSubalgebra

noncomputable section

open LieAlgebra Module

namespace Langlands.Algebra

open Langlands.LinearAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A subalgebra is toral when it is abelian and all its elements have
    semisimple adjoint action on the ambient algebra. -/
def IsToralLieSubalgebra (H : LieSubalgebra K L) : Prop :=
  (∀ x y : H, ⁅x, y⁆ = 0) ∧ ∀ x : H, (LieAlgebra.ad K L (x : L)).IsSemisimple

variable [PerfectField K] [FiniteDimensional K L] [IsKilling K (L ⧸ center K L)]
  (e : L ≃ₗ⁅K⁆ L)

local notation "F" => lieEquivFixedSubalgebra e
local notation "D" => derivedSeries K L 1

private theorem adjointJordanSemisimpleElement_fixed {x : L} (hx : e x = x) :
    e (adjointJordanSemisimpleElement (K := K) x : L) =
      (adjointJordanSemisimpleElement (K := K) x : L) := by
  let s := adjointJordanSemisimpleElement (K := K) x
  let A := LieAlgebra.ad K L x
  have hA : A.comp e.toLinearMap = e.toLinearMap.comp A := by
    ext y
    change ⁅x, e y⁆ = e ⁅x, y⁆
    rw [e.map_lie, hx]
  have hS : (LieAlgebra.ad K L (s : L)).comp e.toLinearMap =
      e.toLinearMap.comp (LieAlgebra.ad K L (s : L)) := by
    rw [ad_adjointJordanSemisimpleElement]
    exact jordanSemisimplePart_intertwines e.toLinearMap hA
  have hZ : e (s : L) - s ∈ center K L := by
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    have h := LinearMap.congr_fun hS z
    change ⁅(s : L), e z⁆ = e ⁅(s : L), z⁆ at h
    change ⁅e z, e (s : L) - s⁆ = 0
    rw [← lie_skew, sub_lie, ← e.map_lie, ← h, sub_self, neg_zero]
  have heD : e (s : L) ∈ D := by
    apply LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
    exact LieIdeal.mem_map (f := e.toLieHom) s.2
  have hsD : e (s : L) - s ∈ D := (D).sub_mem heD s.2
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint
      _ hZ hsD)

open private mem_center_of_killingForm_lieEquivFixed_zero from
  Langlands.Algebra.ReductiveLieEquivFixedSubalgebra

/-- A split abelian fixed subalgebra in a reductive Lie algebra is toral.
    The nilpotent part of each fixed element is Killing-orthogonal to
    the fixed space and hence central in the ambient algebra. -/
theorem isToralLieSubalgebra_lieEquivFixedSubalgebra
    (hcompl : IsCompl (LinearMap.range (e.toLinearMap - 1)) (F).toSubmodule)
    (habelian : ∀ x y : F, ⁅x, y⁆ = 0) :
    IsToralLieSubalgebra (F) := by
  refine ⟨habelian, fun x => ?_⟩
  let s := adjointJordanSemisimpleElement (K := K) (x : L)
  let n := adjointJordanNilpotentElement (K := K) (x : L)
  have hx : e (x : L) = (x : L) := (mem_lieEquivFixedSubalgebra_iff e _).mp x.2
  have hs : e (s : L) = (s : L) := adjointJordanSemisimpleElement_fixed e hx
  have hn : n ∈ F := (mem_lieEquivFixedSubalgebra_iff e n).mpr (by
    change e ((x : L) - s) = (x : L) - s
    rw [map_sub, hx, hs])
  let n₀ : F := ⟨n, hn⟩
  have hnil : IsNilpotent (LieAlgebra.ad K L n) :=
    isNilpotent_ad_adjointJordanNilpotentElement (K := K) (x : L)
  have horth (y : F) : killingForm K L n (y : L) = 0 := by
    have hlie : ⁅n, (y : L)⁆ = 0 := congrArg Subtype.val (habelian n₀ y)
    have hcomm : Commute (LieAlgebra.ad K L n) (LieAlgebra.ad K L (y : L)) := by
      apply sub_eq_zero.mp
      change ⁅LieAlgebra.ad K L n, LieAlgebra.ad K L (y : L)⁆ = 0
      rw [← LieHom.map_lie, hlie, map_zero]
    rw [killingForm_apply_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_right hnil)).eq_zero
  have hcentral : n ∈ center K L :=
    mem_center_of_killingForm_lieEquivFixed_zero e hcompl n₀ horth
  have hzero : LieAlgebra.ad K L n = 0 := by
    ext y
    change ⁅n, y⁆ = 0
    rw [← lie_skew, show ⁅y, n⁆ = 0 from hcentral y, neg_zero]
  rw [← adjointJordanSemisimpleElement_add_nilpotentElement (K := K) (x : L),
    map_add, hzero, add_zero]
  exact isSemisimple_ad_adjointJordanSemisimpleElement (K := K) (x : L)

end Langlands.Algebra
