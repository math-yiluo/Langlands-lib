import Langlands.Endoscopy.LieGlobal.Grading
import Mathlib.Data.Set.Finite.Lemmas

/-! # Projecting a grading element to an invariant complement -/

noncomputable section

namespace Langlands.Endoscopy.LieGlobal

universe u v

namespace Grading

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

local notation "ad" => LieAlgebra.ad k L
local notation "E" H:arg n:arg => Module.End.eigenspace (ad H) ((n : ℕ) : k)

private theorem degree_add {i j : ℕ} {H X Z : L} (hi : X ∈ E H i) (hj : Z ∈ E H j) :
    ⁅X, Z⁆ ∈ E H (i + j) := by
  rw [Module.End.mem_eigenspace_iff] at hi hj ⊢
  change ⁅H, X⁆ = _ at hi
  change ⁅H, Z⁆ = _ at hj
  change ⁅H, ⁅X, Z⁆⁆ = _
  rw [leibniz_lie, hi, hj, smul_lie, lie_smul, Nat.cast_add, add_smul]

private theorem grading_bracket {H X : L} (hX : X ∈ ⨆ i : ℕ, E H i) :
    ⁅X, H⁆ ∈ ⨆ j : ℕ, E H (j + 1) := by
  refine Submodule.iSup_induction _ (motive := fun x => ⁅x, H⁆ ∈ ⨆ j : ℕ, E H (j + 1))
    hX ?_ ?_ ?_
  · intro i x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    change ⁅H, x⁆ = _ at hx
    rw [← lie_skew, hx]
    cases i with
    | zero => simp
    | succ j =>
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem j (Module.End.mem_eigenspace_iff.mpr hx)))
  · simp
  · intro x y hx hy
    rw [add_lie]
    exact Submodule.add_mem _ hx hy

private theorem stable {H X : L} (hX : X ∈ ⨆ i : ℕ, E H i) :
    (⨆ j : ℕ, E H (j + 1)) ∈ (ad X).invtSubmodule := by
  intro Z hZ
  let U := ⨆ j : ℕ, E H (j + 1)
  change ⁅X, Z⁆ ∈ U
  refine Submodule.iSup_induction _ (motive := fun x => ⁅x, Z⁆ ∈ U) hX ?_ ?_ ?_
  · intro i x hx
    refine Submodule.iSup_induction _ (motive := fun z => ⁅x, z⁆ ∈ U) hZ ?_ ?_ ?_
    · intro j z hz
      change ⁅x, z⁆ ∈ ⨆ l : ℕ, E H (l + 1)
      apply Submodule.mem_iSup_of_mem (i + j)
      rw [Nat.add_assoc]
      exact degree_add hx hz
    · simp
    · intro z w hz hw
      rw [lie_add]
      exact U.add_mem hz hw
  · simp
  · intro x y hx hy
    rw [add_lie]
    exact U.add_mem hx hy

private theorem top_vector [CharZero k] [FiniteDimensional k L] (H : L)
    (hpos : ∃ n : ℕ, 0 < n ∧ (ad H).HasEigenvalue (n : k)) :
    ∃ (n : ℕ) (Z : L), 0 < n ∧ (ad H).HasEigenvector (n : k) Z ∧
      ∀ U ∈ ⨆ j : ℕ, E H (j + 1), ⁅U, Z⁆ = 0 := by
  let S := {i : ℕ | (ad H).HasEigenvalue (i : k)}
  have hfin : S.Finite :=
    (ad H).finite_hasEigenvalue.preimage (Nat.cast_injective (R := k)).injOn
  obtain ⟨i, hi, hiS⟩ := hpos
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image S id hfin ⟨i, hiS⟩
  obtain ⟨Z, hz⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hn
  refine ⟨n, Z, lt_of_lt_of_le hi (hmax i hiS), hz, fun U hU => ?_⟩
  refine Submodule.iSup_induction _ (motive := fun u => ⁅u, Z⁆ = 0) hU ?_ ?_ ?_
  · intro j u hu
    by_contra h
    have he : j + 1 + n ∈ S :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨degree_add hu hz.1, h⟩
    have : j + 1 + n ≤ n := hmax _ he
    omega
  · exact zero_lie _
  · intro x y hx hy
    rw [add_lie, hx, hy, add_zero]

end Grading

theorem grading : GradingStatement.{u,v} := by
  intro k _ _ L _ _ _ H X hss hX hpos
  let U := ⨆ j : ℕ, (LieAlgebra.ad k L H).eigenspace ((j + 1 : ℕ) : k)
  have hs : U ∈ (LieAlgebra.ad k L X).invtSubmodule := Grading.stable hX
  obtain ⟨W, hw, hc⟩ := Module.End.isSemisimple_iff.mp hss U hs
  have hH : H ∈ U ⊔ W := hc.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨u, hu, Y, hy, hsum⟩ := Submodule.mem_sup.mp hH
  have hxy : ⁅X, Y⁆ = 0 := by
    have h : ⁅X, H⁆ ∈ U := Grading.grading_bracket hX
    rw [← hsum, lie_add] at h
    exact (Submodule.disjoint_def.mp hc.disjoint) ⁅X, Y⁆
      ((U.add_mem_iff_right (hs hu)).mp h) (hw hy)
  obtain ⟨n, Z, hn, hz, hzU⟩ := Grading.top_vector H hpos
  refine ⟨Y, n, hxy, hn, Module.End.hasEigenvalue_of_hasEigenvector
    (x := Z) ⟨Module.End.mem_eigenspace_iff.mpr ?_, hz.2⟩⟩
  have h : ⁅H, Z⁆ = (n : k) • Z := hz.apply_eq_smul
  rw [← hsum, add_lie, hzU u hu, zero_add] at h
  exact h

end Langlands.Endoscopy.LieGlobal
