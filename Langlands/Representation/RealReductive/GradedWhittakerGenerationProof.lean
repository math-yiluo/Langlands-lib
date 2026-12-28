import Langlands.Representation.RealReductive.GradedWhittakerGenerationStatement
import Langlands.Representation.RealReductive.FilteredWhittakerGenerationProof

/-! # The weighted word filtration of a Lie action -/

noncomputable section

namespace Langlands.RealReductive

open Module

universe u v

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] {V : Type v} [AddCommGroup V]
  [Module ℂ V] {n : ℕ}

private theorem weight_bracket {D Z W : L} {a b : ℤ}
    (hZ : ⁅D, Z⁆ = (a : ℝ) • Z) (hW : ⁅D, W⁆ = (b : ℝ) • W) :
    ⁅D, ⁅Z, W⁆⁆ = ((a + b : ℤ) : ℝ) • ⁅Z, W⁆ := by
  rw [leibniz_lie, hZ, hW, smul_lie, lie_smul, Int.cast_add, add_smul]

private theorem raise_weight (w : Fin n → ℤ) (hw : ∀ i, 0 < w i)
    (N : Fin n → End ℂ V) (F : ℤ → Submodule ℂ V) (U : Submodule ℂ V)
    (hneg : ∀ m, m < 0 → F m = ⊥) (hle : ∀ m, F m ≤ U)
    (hdown : ∀ i m, ∀ v ∈ F m, N i v ∈ F (m - w i))
    (hmem : ∀ m, 0 ≤ m → ∀ v ∈ U, (∀ i, N i v ∈ F (m - w i)) → v ∈ F m)
    (D : L) (A : L →ₗ[ℝ] End ℂ V) (hU : ∀ Z, ∀ v ∈ U, A Z v ∈ U)
    (X : Fin n → L) (hX : ∀ i, ⁅D, X i⁆ = (w i : ℝ) • X i)
    (hbr : ∀ i Z v, N i (A Z v) = A Z (N i v) + A ⁅X i, Z⁆ v)
    (hpos : ∀ k : ℤ, 0 < k → ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z →
      ∀ m, ∀ v ∈ F m, A Z v ∈ F (m + 1 - k)) :
    ∀ k : ℤ, ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z →
      ∀ m, ∀ v ∈ F m, A Z v ∈ F (m + 1 - k) := by
  suffices aux : ∀ d : ℕ, ∀ k : ℤ, ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z →
      ∀ m, m + 1 - k < d → ∀ v ∈ F m, A Z v ∈ F (m + 1 - k) by
    intro k Z hZ m
    exact aux (m + 2 - k).toNat k Z hZ m (by omega)
  intro d
  induction d with
  | zero =>
    intro k Z hZ m hm v hv
    by_cases hk : 0 < k
    · exact hpos k hk Z hZ m v hv
    rw [hneg m (by omega), Submodule.mem_bot] at hv
    simp [hv]
  | succ d ih =>
    intro k Z hZ m hm v hv
    by_cases hk : 0 < k
    · exact hpos k hk Z hZ m v hv
    by_cases ht : m < 0
    · rw [hneg m ht, Submodule.mem_bot] at hv
      simp [hv]
    refine hmem _ (by omega) _ (hU Z v (hle m hv)) (fun i => ?_)
    have hi := hw i
    have ha := ih k Z hZ (m - w i) (by omega) _ (hdown i m v hv)
    have hb := ih (w i + k) _ (weight_bracket (hX i) hZ) m (by omega) v hv
    rw [show m - w i + 1 - k = m + 1 - k - w i by omega] at ha
    rw [show m + 1 - (w i + k) = m + 1 - k - w i by omega] at hb
    rw [hbr]
    exact (F _).add_mem ha hb

set_option maxHeartbeats 1600000 in
theorem gradedWhittakerGeneration : GradedWhittakerGeneration.{u,v} := by
  intro L _ _ V _ _ A ψ D n w X Y U S hA hmono hw hX hY hspan hψ hdiag hoff hU hS hbase
  let B : L →ₗ[ℝ] End ℂ V :=
    A - ((LinearMap.lsmul ℂ V).restrictScalars ℝ).comp ψ
  let N := fun i => B (X i)
  let c := fun i => (ψ ⁅X i, Y i⁆)⁻¹
  let T := fun i => c i • A (Y i)
  have bval (Z : L) (v : V) : B Z v = A Z v - ψ Z • v := rfl
  have nval (i : Fin n) (v : V) : N i v = A (X i) v - ψ (X i) • v := rfl
  let F (m : ℤ) : Submodule ℂ V :=
    U ⊓ ⨅ (l : List (Fin n)) (_ : m < (l.map w).sum), LinearMap.ker (l.map N).prod
  have mem (m : ℤ) (v : V) :
      v ∈ F m ↔ v ∈ U ∧ ∀ l : List (Fin n), m < (l.map w).sum → (l.map N).prod v = 0 := by
    simp only [F, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  have le (m : ℤ) : F m ≤ U := inf_le_left
  have mono : Monotone F := by
    intro a b hab v hv
    obtain ⟨hu, h⟩ := (mem _ _).mp hv
    exact (mem _ _).mpr ⟨hu, fun l hl => h l (hab.trans_lt hl)⟩
  have neg (m : ℤ) (hm : m < 0) : F m = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    simpa using ((mem _ _).mp hv).2 [] (by simpa using hm)
  have down (i : Fin n) (m : ℤ) (v : V) (hv : v ∈ F m) : N i v ∈ F (m - w i) := by
    obtain ⟨hu, h⟩ := (mem _ _).mp hv
    refine (mem _ _).mpr ⟨U.sub_mem (hU _ v hu) (U.smul_mem _ hu), fun l hl => ?_⟩
    have ht : m < ((l ++ [i]).map w).sum := by
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    simpa only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      End.mul_apply] using h _ ht
  have make (m : ℤ) (hm : 0 ≤ m) (v : V) (hv : v ∈ U)
      (h : ∀ i, N i v ∈ F (m - w i)) : v ∈ F m := by
    refine (mem _ _).mpr ⟨hv, fun l hl => ?_⟩
    induction l using List.reverseRecOn with
    | nil => exact (hm.not_gt (by simpa using hl)).elim
    | append_singleton l i _ =>
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hl
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, End.mul_apply]
      exact ((mem _ _).mp (h i)).2 l (by omega)
  have span (k : ℤ) (hk : 0 < k) (Z : L) (hZ : ⁅D, Z⁆ = (k : ℝ) • Z) :
      B Z ∈ Submodule.span ℂ (N '' {i | w i = k}) := by
    have h := hspan k hk Z hZ
    clear hZ
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_of_tower_mem _ a ha
  have pos (k : ℤ) (hk : 0 < k) (Z : L) (hZ : ⁅D, Z⁆ = (k : ℝ) • Z)
      (m : ℤ) (v : V) (hv : v ∈ F m) : B Z v ∈ F (m - k) := by
    have h := span k hk Z hZ
    generalize B Z = Q at h ⊢
    induction h using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i, hi, rfl⟩ := hq
      change w i = k at hi
      rw [← hi]
      exact down i m v hv
    | zero => exact (F _).zero_mem
    | add _ _ _ _ ha hb => exact (F _).add_mem ha hb
    | smul a _ _ ha => exact (F _).smul_mem a ha
  have comm (i : Fin n) (Z : L) (v : V) :
      N i (A Z v) = A Z (N i v) + A ⁅X i, Z⁆ v := by
    rw [nval, nval, hA, map_sub, map_smul, LinearMap.sub_apply, End.mul_apply, End.mul_apply]
    abel
  have up := raise_weight w hw N F U neg le down make D A hU X hX comm (by
    intro k hk Z hZ m v hv
    have hp := mono (show m - k ≤ m + 1 - k by omega) (pos k hk Z hZ m v hv)
    rw [bval] at hp
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | h
    · simpa only [add_sub_cancel_right, sub_add_cancel] using
        (F m).add_mem (by simpa using hp : A Z v - ψ Z • v ∈ F m) ((F m).smul_mem (ψ Z) hv)
    · simpa only [hψ k h Z hZ, zero_smul, sub_zero] using hp)
  have all : ∀ m, F m ≤ S := by
    apply filteredWhittakerGeneration w N T F S hw neg
    · intro m hm v hv h
      refine make _ (by omega) v (le _ hv) (fun i => ?_)
      rw [show m - 1 - w i = m - w i - 1 by omega]
      exact h i
    · exact down
    · intro i m v hv
      have h := up _ _ (hY i) m v hv
      rw [show m + 1 - (1 - w i) = m + w i by omega] at h
      exact (F _).smul_mem (c i) h
    · intro i j _
      have ht := weight_bracket (hX j) (hX i)
      rw [add_comm (w j)] at ht
      have hw' : 1 < w i + w j := by have := hw i; have := hw j; omega
      have br : N j * N i - N i * N j = B ⁅X j, X i⁆ := by
        ext v
        simp only [LinearMap.sub_apply, End.mul_apply, nval, bval, hψ _ hw' _ ht, zero_smul,
          sub_zero, hA, map_sub, map_smul, smul_sub, smul_smul, mul_comm (ψ (X j))]
        abel
      rw [br]
      apply Submodule.span_mono _ (span _ (by omega) _ ht)
      rintro _ ⟨k, hk, rfl⟩
      change w k = w i + w j at hk
      exact ⟨k, ⟨lt_of_not_ge (fun h => by have := hmono h; have := hw i; omega), hk⟩, rfl⟩
    · intro i j hij m v hv
      have ht := weight_bracket (hX j) (hY i)
      have hk : 0 < w j + (1 - w i) := by have := hmono hij; omega
      have hp := pos _ hk _ ht m v hv
      rw [show m - (w j + (1 - w i)) = m + w i - w j - 1 by omega] at hp
      have hδ : c i • (ψ ⁅X j, Y i⁆ • v) = (if i = j then v else 0) := by
        rcases hij.eq_or_lt with rfl | h
        · simp [c, inv_smul_smul₀ (hdiag i)]
        · simp [h.ne, hoff i j h]
      change N j (c i • A (Y i) v) - c i • A (Y i) (N j v) - _ ∈ _
      rw [map_smul, comm, ← hδ, smul_add, add_sub_cancel_left, ← smul_sub]
      exact (F _).smul_mem _ hp
    · intro v hv
      refine hbase v (le _ hv) (fun i => ?_)
      have h := down i _ _ hv
      rw [neg _ (by have := hw i; omega), Submodule.mem_bot, nval, sub_eq_zero] at h
      exact h
    · exact fun i v hv => S.smul_mem (c i) (hS i v hv)
  exact fun m v hv h => all m ((mem m v).mpr ⟨hv, h⟩)

end Langlands.RealReductive
