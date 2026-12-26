import Langlands.Endoscopy.Archimedean.SplitActions
import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Representation.RealReductive.LieAlgebraCentralRadical
import Langlands.Representation.RealReductive.HilbertSplitGrowth

/-! # Restricted weights and the central action determine the split action -/

noncomputable section
open Langlands.RealReductive LieAlgebra

namespace Langlands.Endoscopy.Archimedean

universe d u

namespace SplitAction

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}

private abbrev Weight (P : ParabolicPair R) :=
  {α : Module.Dual ℝ P.splitPart // P.rootSpace α ≠ ⊥}

private theorem finite_weight (P : ParabolicPair R) : Finite (Weight P) :=
  Set.finite_coe_iff.mpr P.finite_rootSpace_ne_bot

private theorem split_inj (P : ParabolicPair R) : Function.Injective P.splitLieMap :=
  fun _ _ h => Subtype.ext (congrArg (fun z : R.lieAlgebra => (z : 𝔸)) h)

private theorem preserves_weight {A : Module.End ℝ P.splitPart}
    (h : ∀ Y, φ (P.splitLieMap Y) = P.splitLieMap (A Y)) (α : Weight P) :
    P.rootSpace (α.val.comp A) ≠ ⊥ := by
  obtain ⟨X, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot α.property
  obtain ⟨hX, he⟩ := P.mem_rootSpace.mp hx
  let x : R.lieAlgebra := ⟨X, hX⟩
  have eq (Y : P.splitPart) : ⁅P.splitLieMap Y, x⁆ = α.val Y • x := Subtype.ext (he Y)
  have hm : (φ.symm x : 𝔸) ∈ P.rootSpace (α.val.comp A) := by
    refine P.mem_rootSpace.mpr ⟨(φ.symm x).property, fun Y => ?_⟩
    have e : ⁅P.splitLieMap Y, φ.symm x⁆ = α.val (A Y) • φ.symm x := by
      apply φ.injective
      change φ ⁅P.splitLieMap Y, φ.symm x⁆ = φ (α.val (A Y) • φ.symm x)
      rw [φ.map_lie, h, φ.apply_symm_apply, map_smul, φ.apply_symm_apply, eq]
    exact congrArg Subtype.val e
  intro hb
  rw [hb, Submodule.mem_bot] at hm
  have hz : φ.symm x = 0 := Subtype.ext hm
  have hz' := φ.symm.injective (hz.trans (map_zero φ.symm).symm)
  exact hn (congrArg Subtype.val hz')

private def pull (A : splitActions P θ) (α : Weight P) : Weight P :=
  ⟨α.val.comp A.val, by
    obtain ⟨_, _, h⟩ := A.property
    exact preserves_weight h α⟩

private theorem pull_inj (A : splitActions P θ) : Function.Injective (pull A) := by
  obtain ⟨φ, _, h⟩ := A.property
  have hs : Function.Surjective A.val := by
    apply LinearMap.injective_iff_surjective.mp
    intro x y he
    apply split_inj P
    apply φ.injective
    change φ (P.splitLieMap x) = φ (P.splitLieMap y)
    rw [h, h, he]
  intro α β he
  apply Subtype.ext
  ext x
  obtain ⟨y, rfl⟩ := hs x
  exact LinearMap.congr_fun (congrArg Subtype.val he) y

private theorem eq_of_weights (x y : P.splitPart)
    (hw : ∀ α : Weight P, α.val x = α.val y)
    (hd : P.splitLieMap x - P.splitLieMap y ∈ derivedSeries ℝ R.lieAlgebra 1) : x = y := by
  have hc : P.splitLieMap (x - y) ∈ center ℝ R.lieAlgebra := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    have h0 (α) (hα : α ∈ P.positiveRoots) : α (x - y) = 0 := by
      rw [map_sub, hw ⟨α,hα.1.2⟩, sub_self]
    exact Subtype.ext (sub_eq_zero.mpr (SplitGrowth.commute_of_rootKernel P h0 z).eq.symm)
  rw [map_sub] at hc
  have h := Langlands.Algebra.isCompl_center_derived_of_radical_eq_center
    R.hasCentralRadical_lieAlgebra.radical_eq_center
  exact split_inj P (sub_eq_zero.mp (Submodule.disjoint_def.mp h.disjoint _ hc hd))

private theorem map_derived (φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) {D : R.lieAlgebra}
    (hd : D ∈ derivedSeries ℝ R.lieAlgebra 1) : φ D ∈ derivedSeries ℝ R.lieAlgebra 1 :=
  LieIdeal.derivedSeries_map_le (f := φ.toLieHom) 1 (LieIdeal.mem_map hd)

private theorem finite (P : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) :
    (splitActions P θ).Finite := by
  have : Finite (Weight P) := finite_weight P
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (pull (P := P) (θ := θ))
  intro A B h
  apply Subtype.ext
  ext Y : 1
  apply eq_of_weights
  · intro α
    exact LinearMap.congr_fun (congrArg Subtype.val (congrFun h α)) Y
  · obtain ⟨φ, hc, ha⟩ := A.property
    obtain ⟨ψ, hc', hb⟩ := B.property
    obtain ⟨Z, hz, D, hd, he⟩ := R.exists_add_mem_center_mem_derived (P.splitLieMap Y)
    rw [← ha, ← hb, he, map_add, map_add, hc _ hz, hc' _ hz, add_sub_add_left_eq_sub]
    exact (derivedSeries ℝ R.lieAlgebra 1).sub_mem (map_derived φ hd) (map_derived ψ hd)

private theorem weight_period (A : splitActions P θ) :
    ∃ m : ℕ, 0 < m ∧ ∀ α, (pull A)^[m] α = α := by
  have : Finite (Weight P) := finite_weight P
  obtain ⟨i, j, hij, he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (pull A)^[n]) (fun _ => Set.mem_univ _)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, fun α => ?_⟩
  apply (pull_inj A).iterate i
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]
  exact congrFun he.symm α

private theorem pull_apply (A : splitActions P θ) (k : ℕ) (α : Weight P) (Y : P.splitPart) :
    ((pull A)^[k] α).val Y = α.val (A.val^[k] Y) := by
  induction k generalizing Y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact ih (A.val Y)

private theorem central (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (Z : R.lieAlgebra)
    (hz : Z ∈ center ℝ R.lieAlgebra) : θ Z ∈ center ℝ R.lieAlgebra := by
  rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
  intro X
  obtain ⟨Y, rfl⟩ := θ.surjective X
  exact (θ.map_lie Y Z).symm.trans (by rw [hz Y, map_zero])

private theorem congr_central (A : splitActions P θ) (k : ℕ) (Y : P.splitPart)
    (Z : R.lieAlgebra) (hz : Z ∈ center ℝ R.lieAlgebra)
    (hd : P.splitLieMap Y - Z ∈ derivedSeries ℝ R.lieAlgebra 1) :
    θ^[k] Z ∈ center ℝ R.lieAlgebra ∧
    P.splitLieMap (A.val^[k] Y) - θ^[k] Z ∈ derivedSeries ℝ R.lieAlgebra 1 := by
  induction k with
  | zero => exact ⟨hz, hd⟩
  | succ k ih =>
    obtain ⟨φ, hc, ha⟩ := A.property
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨central θ _ ih.1, ?_⟩
    have h := map_derived φ ih.2
    rw [map_sub, ha, hc _ ih.1] at h
    exact h

private theorem periodic (A : splitActions P θ) (n : ℕ) (hn : 0 < n)
    (hc : ∀ Z ∈ center ℝ R.lieAlgebra, θ^[n] Z = Z) :
    ∃ m : ℕ, 0 < m ∧ ∀ Y, A.val^[m] Y = Y := by
  obtain ⟨m, hm, hp⟩ := weight_period A
  refine ⟨m * n, Nat.mul_pos hm hn, fun Y => ?_⟩
  apply eq_of_weights
  · intro α
    rw [← pull_apply, Function.iterate_mul, Function.iterate_fixed (hp α)]
  · obtain ⟨Z, hz, D, hd, he⟩ := R.exists_add_mem_center_mem_derived (P.splitLieMap Y)
    have hd' : P.splitLieMap Y - Z ∈ derivedSeries ℝ R.lieAlgebra 1 := by
      rw [he, add_sub_cancel_left]
      exact hd
    have h := (congr_central A (m * n) Y Z hz hd').2
    rw [show θ^[m * n] Z = Z by
      rw [Nat.mul_comm, Function.iterate_mul, Function.iterate_fixed (hc Z hz)]] at h
    rw [← sub_sub_sub_cancel_right _ _ Z]
    exact (derivedSeries ℝ R.lieAlgebra 1).sub_mem h hd'

end SplitAction

theorem splitActions_finite : SplitActionsStatement.{d,u} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P θ
  refine ⟨SplitAction.finite P θ, ?_⟩
  rintro ⟨n, hn, hc⟩ A ha
  exact SplitAction.periodic ⟨A, ha⟩ n hn hc

end Langlands.Endoscopy.Archimedean
