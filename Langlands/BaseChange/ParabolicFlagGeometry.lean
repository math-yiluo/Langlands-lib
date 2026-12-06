import Langlands.BaseChange.FlagTransitivity
import Langlands.Group.GL.ConjugatePairRefinementRankProof
import Mathlib.Data.Fintype.BigOperators

namespace Langlands.BaseChange

universe u

open GeneralLinear Module ConjugatePairRefinementRankProof
open scoped Matrix

variable {K : Type u} [Field K] {n : ℕ}

private noncomputable def flagCoordinates (B : BlockShape n) (m : ℕ) :
    flag (K := K) B m ≃ₗ[K] ({i : Fin n // (B.coordinateBlock i : ℕ) < m} → K) where
  toFun x i := x.1 i.1
  invFun x := ⟨fun i => if hi : (B.coordinateBlock i : ℕ) < m then x ⟨i, hi⟩ else 0,
    fun i hi => dite_eq_right (not_lt.mpr hi)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if hi : (B.coordinateBlock i : ℕ) < m then x.1 i else 0) = x.1 i
    by_cases hi : (B.coordinateBlock i : ℕ) < m
    · simp [hi]
    · simp [hi, x.2 i (Nat.le_of_not_gt hi)]
  right_inv x := by
    funext i
    exact dite_eq_left i.2

private theorem finrank_flag (B : BlockShape n) (m : ℕ) :
    finrank K (flag (K := K) B m) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin B.length => (i : ℕ) < m), B.size i := by
  let e : {i : Fin n // (B.coordinateBlock i : ℕ) < m} ≃
      Σ j : {i : Fin B.length // (i : ℕ) < m}, Fin (B.size j.1) :=
    (Equiv.subtypeEquiv B.indexEquiv.symm (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv (fun i => Fin (B.size i)) (fun i => (i : ℕ) < m))
  rw [(flagCoordinates (K := K) B m).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (by simp) B.size).symm

/-- In the standard flag the quotient at a block has the dimension of that block. -/
theorem parabolicFlagRankStep (B : BlockShape n) (i : Fin B.length) :
    finrank K (flag (K := K) B (i.val + 1)) = finrank K (flag (K := K) B i.val) + B.size i := by
  classical
  have h : Finset.univ.filter (fun j : Fin B.length => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin B.length => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      exact (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim Or.inr (fun h => Or.inl (Fin.ext h))
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  rw [finrank_flag, finrank_flag, h, Finset.sum_insert (by simp), add_comm]

/-- Flags with the dimensions prescribed by a standard block parabolic. -/
def ParabolicFlag (K : Type u) [Field K] (B : BlockShape n) :=
  {F : Fin (B.length + 1) → Submodule K (Fin n → K) //
    Monotone F ∧ ∀ i, finrank K (F i) = finrank K (flag (K := K) B i.val)}

/-- The coordinate flag with the prescribed block dimensions. -/
def standardParabolicFlag (K : Type u) [Field K] (B : BlockShape n) : ParabolicFlag K B :=
  ⟨fun i => flag B i.val, fun _ _ hij _ hv x hx => hv x (le_trans hij hx), fun _ => rfl⟩

private noncomputable def coordinateLinearEquiv :
    GeneralLinear n K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)

noncomputable instance (B : BlockShape n) : MulAction (GeneralLinear n K) (ParabolicFlag K B) where
  smul g F := ⟨fun i => (F.1 i).map (coordinateLinearEquiv g).toLinearMap,
    fun _ _ hij => Submodule.map_mono (F.2.1 hij),
    fun i => ((coordinateLinearEquiv g).finrank_map_eq (F.1 i)).trans (F.2.2 i)⟩
  one_smul F := by
    apply Subtype.ext
    funext i
    change (F.1 i).map (coordinateLinearEquiv (1 : GeneralLinear n K)).toLinearMap = _
    rw [map_one]
    change (F.1 i).map (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) = F.1 i
    exact Submodule.map_id (F.1 i)
  mul_smul g h F := by
    apply Subtype.ext
    funext i
    change (F.1 i).map (coordinateLinearEquiv (g * h)).toLinearMap =
      ((F.1 i).map (coordinateLinearEquiv h).toLinearMap).map (coordinateLinearEquiv g).toLinearMap
    rw [map_mul, ← Submodule.map_comp]
    rfl

/-- The action fixes a flag precisely when the matrix preserves every step. -/
theorem smul_parabolicFlag_eq_iff {B : BlockShape n} (g : GeneralLinear n K)
    (F : ParabolicFlag K B) :
    g • F = F ↔ ∀ i, ∀ x ∈ F.1 i, (g : Matrix (Fin n) (Fin n) K) *ᵥ x ∈ F.1 i := by
  constructor
  · intro h i x hx
    have hi := congrFun (congrArg Subtype.val h) i
    change (F.1 i).map (coordinateLinearEquiv g).toLinearMap = F.1 i at hi
    rw [← hi]
    exact Submodule.mem_map_of_mem hx
  · intro h
    apply Subtype.ext
    funext i
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.map_le_iff_le_comap.mpr (h i))
      ((coordinateLinearEquiv g).finrank_map_eq (F.1 i))

/-- The general linear group is transitive on the flags of the specified
dimensions, with the given standard parabolic as the stabilizer. -/
def ParabolicFlagGeometryStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (B : BlockShape n),
    (∀ F : ParabolicFlag K B, ∃ g : GeneralLinear n K, g • standardParabolicFlag K B = F) ∧
    MulAction.stabilizer (GeneralLinear n K) (standardParabolicFlag K B) = B.parabolic K

/-- Apply flag transitivity and identify the stabilizer by its block entries. -/
theorem parabolicFlagGeometry : ParabolicFlagGeometryStatement.{u} := by
  intro K _ n B
  constructor
  · intro F
    let F₀ := standardParabolicFlag K B
    obtain ⟨e, he⟩ := flagTransitivity K (Fin n → K) (Fin n → K) (B.length + 1) F₀.1 F.1
      rfl F₀.2.1 F.2.1 (fun i => (F.2.2 i).symm)
    refine ⟨coordinateLinearEquiv.symm e, Subtype.ext (funext fun i => ?_)⟩
    change (F₀.1 i).map (coordinateLinearEquiv (coordinateLinearEquiv.symm e)).toLinearMap =
      F.1 i
    simpa only [MulEquiv.apply_symm_apply] using he i
  · ext g
    rw [MulAction.mem_stabilizer_iff, smul_parabolicFlag_eq_iff]
    constructor
    · intro h
      exact mem_parabolic_of_flag B g fun m hm => h ⟨m, Nat.lt_succ_of_le hm⟩
    · intro hg i x hx
      exact mulVec_mem_flag B hg hx

end Langlands.BaseChange
