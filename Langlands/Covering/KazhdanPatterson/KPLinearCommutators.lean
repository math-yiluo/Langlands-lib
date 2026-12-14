import Langlands.Covering.KazhdanPatterson.KPLinearMixedApproximation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (n : ℕ)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
open Filter Topology
open scoped commutatorElement

local instance : DecidableEq (Place K) := Classical.decEq _
local notation "A" => AdelicGroupPoints K GLₙ

/-- Invariance under the local derived groups away from a finite set. -/
def KPOutsideCommutatorInvariant (s : Finset (Place K)) (φ : A → ℂ) : Prop :=
  ∀ i : Place K, i ∉ s → ∀ a b : PlaceGroupPoints K GLₙ i, ∀ x : A,
    φ (x * ofPlace K GLₙ i ⁅a, b⁆) = φ x

variable {K n} {s : Finset (Place K)} {φ : AdelicGroupPoints K GLₙ → ℂ}

private theorem left_local (h : KPOutsideCommutatorInvariant K n s φ)
    (i : Place K) (hi : i ∉ s) (a b : PlaceGroupPoints K GLₙ i) (x : A) :
    φ (ofPlace K GLₙ i ⁅a, b⁆ * x) = φ x := by
  let y := atPlace K GLₙ i x
  refine (congrArg φ ?_).trans (h i hi (y⁻¹ * a * y) (y⁻¹ * b * y) x)
  apply ext_atPlace K GLₙ
  intro j
  rw [map_mul, map_mul]
  by_cases hj : j = i
  · subst j
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    change ⁅a, b⁆ * y = y * _
    simp only [commutatorElement_def, mul_inv_rev, inv_inv]
    group
  · rw [atPlace_ofPlace_of_ne K GLₙ i j hj, atPlace_ofPlace_of_ne K GLₙ i j hj, one_mul, mul_one]

private theorem truncate_comm (t : Finset (Place K)) (a b : A) :
    truncate K GLₙ t ⁅a, b⁆ = ⁅truncate K GLₙ t a, truncate K GLₙ t b⁆ := by
  apply ext_atPlace K GLₙ
  intro i
  by_cases hi : i ∈ t <;> simp [hi]

private theorem left_truncated (h : KPOutsideCommutatorInvariant K n s φ) (hc : Continuous φ)
    (a b x : A) : φ (⁅truncate K GLₙ s a, truncate K GLₙ s b⁆ * x) = φ (⁅a,b⁆ * x) := by
  rw [← truncate_comm s a b]
  have he (t : Finset (Place K)) : φ (truncate K GLₙ (t ∪ s) ⁅a,b⁆ * x) =
      φ (truncate K GLₙ s ⁅a,b⁆ * x) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.empty_union]
    | @insert i t hi ih =>
      rw [Finset.insert_union]
      by_cases hmem : i ∈ t ∪ s
      · rwa [Finset.insert_eq_of_mem hmem]
      rw [truncate_insert K GLₙ _ _ _ hmem, mul_assoc, map_commutatorElement,
        left_local h i (fun his => hmem (Finset.mem_union_right _ his))]
      exact ih
  have ht := hc.continuousAt.tendsto.comp ((tendsto_truncate K GLₙ ⁅a,b⁆).mul_const x)
  apply tendsto_nhds_unique _ ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  simpa only [Finset.union_eq_left.mpr ht, Function.comp_apply] using (he t).symm

private theorem closed_left {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : H → ℂ} (hf : Continuous f) (v x : H) : IsClosed {z : H | f (⁅z,v⁆ * x) = f x} := by
  apply isClosed_eq _ continuous_const
  simp only [commutatorElement_def]
  fun_prop

private theorem closed_right {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : H → ℂ} (hf : Continuous f) (u x : H) : IsClosed {z : H | f (⁅u,z⁆ * x) = f x} := by
  apply isClosed_eq _ continuous_const
  simp only [commutatorElement_def]
  fun_prop

/-- Left rational invariance propagates local commutator invariance to all places. -/
theorem KPOutsideCommutatorInvariant.global (h : KPOutsideCommutatorInvariant K n s φ)
    (hc : Continuous φ) (hr : ∀ q : RationalGroupPoints K GLₙ, ∀ x, φ (rational K GLₙ q * x) = φ x)
    (a b x : A) : φ (x * ⁅a,b⁆) = φ x := by
  have hall (u v : A) : φ (⁅u,v⁆ * x) = φ x := by
    rw [← left_truncated h hc]
    refine kpMixedApproximation K n s (fun z => φ (⁅z, truncate K GLₙ s v⁆ * x) = φ x) ?_ ?_ u
    · exact closed_left hc _ x
    intro q
    refine kpMixedApproximation K n s
      (fun z => φ (⁅truncate K GLₙ s (rational K GLₙ q), z⁆ * x) = φ x) ?_ ?_ v
    · exact closed_right hc _ x
    intro r
    rw [left_truncated h hc, ← map_commutatorElement]
    exact hr _ _
  rw [show x * ⁅a,b⁆ = (x * ⁅a,b⁆ * x⁻¹) * x by group, conjugate_commutatorElement]
  exact hall _ _

end Langlands.KazhdanPatterson
