import Langlands.Stabilization.Ordinary.Spectral.QuotientDecay
import Langlands.Stabilization.Ordinary.Spectral.LocalSchwartz
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Projecting auxiliary heights modulo central periods -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

open Langlands.Stabilization.Local.Schwartz

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Γ : AddSubgroup E} {P : AddSubgroup Γ}

/-- An auxiliary height projection whose kernel in the lattice agrees
with the central periods up to torsion. -/
structure AuxiliaryHeight (P : AddSubgroup Γ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  proj : E →L[ℝ] V
  period : ∀ b : Γ, b ∈ P → proj b = 0
  kernel : ∀ b : Γ, proj b = 0 → ∃ n : ℕ, 0 < n ∧ n • b ∈ P

namespace AuxiliaryHeight

variable (A : AuxiliaryHeight P V)

/-- Ordinary height of a class of auxiliary heights. -/
def height : (Γ ⧸ P) →+ V :=
  QuotientAddGroup.lift P (A.proj.toLinearMap.toAddMonoidHom.comp Γ.subtype)
    (fun b hb => A.period b hb)

theorem height_mk (b : Γ) : A.height (QuotientAddGroup.mk b) = A.proj b := rfl

theorem height_bound (q : Γ ⧸ P) :
    1 + ‖A.height q‖ ≤ (1 + ‖A.proj‖) * (1 + ‖q‖) := by
  obtain ⟨b, hb, hn⟩ := QuotientAddGroup.exists_norm_mk_lt q zero_lt_one
  have hp : ‖A.height q‖ ≤ ‖A.proj‖ * ‖b‖ := by
    rw [← hb, height_mk]
    exact A.proj.le_opNorm b
  nlinarith [norm_nonneg q, mul_le_mul_of_nonneg_left hn.le (norm_nonneg A.proj)]

variable [FiniteDimensional ℝ E] [DiscreteTopology Γ]

theorem finite_ker : Finite A.height.ker := by
  let _ : DiscreteTopology Γ.toIntSubmodule := inferInstanceAs (DiscreteTopology Γ)
  let _ : AddGroup.FG Γ := Module.Finite.iff_addGroup_fg.mp
    (inferInstanceAs (Module.Finite ℤ Γ.toIntSubmodule))
  let _ : Module.Finite ℤ (Γ ⧸ P) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let _ : AddGroup.FG A.height.ker := Module.Finite.iff_addGroup_fg.mp
    (inferInstanceAs (Module.Finite ℤ A.height.ker.toIntSubmodule))
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro q
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective q.val
  have hz : A.height q.val = 0 := q.property
  rw [← hb, height_mk] at hz
  obtain ⟨n, hn, hp⟩ := A.kernel b hz
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext ?_⟩
  change n • q.val = 0
  rw [← hb, ← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hp

theorem finite_fibre (x : V) : {q | A.height q = x}.Finite := by
  by_cases h : ∃ q, A.height q = x
  · obtain ⟨q, rfl⟩ := h
    let _ := A.finite_ker
    refine (Set.finite_range (fun z : A.height.ker => z.val + q)).subset ?_
    intro i hi
    exact ⟨⟨i - q, by rw [AddMonoidHom.mem_ker, map_sub, show A.height i = A.height q from hi,
      sub_self]⟩, sub_add_cancel i q⟩
  · exact Set.finite_empty.subset fun q hq => (h ⟨q, hq⟩).elim

/-- All auxiliary height classes belonging to a given ordinary height. -/
def fibre (x : V) : Finset (Γ ⧸ P) := (A.finite_fibre x).toFinset

theorem mem_fibre (x : V) (q : Γ ⧸ P) : q ∈ A.fibre x ↔ A.height q = x :=
  Set.Finite.mem_toFinset _

theorem rapid_sum {a : (Γ ⧸ P) → ℂ} (ha : a ∈ rapidSequences (Γ ⧸ P))
    (Λ : AddSubgroup V) :
    (fun x : Λ => ∑ q ∈ A.fibre x, a q) ∈ rapidSequences Λ := by
  intro k
  have hm := (quotient_moments ha k).mul_left ((1 + ‖A.proj‖) ^ k)
  refine ⟨∑' q, (1 + ‖A.proj‖) ^ k * (‖a q‖ * (1 + ‖q‖) ^ k), fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (hm.sum_le_tsum _ (by intros; positivity))
  intro q hq
  have hx : 1 + ‖x‖ ≤ (1 + ‖A.proj‖) * (1 + ‖q‖) := by
    change 1 + ‖(x : V)‖ ≤ _
    rw [← (A.mem_fibre x q).mp hq]
    exact A.height_bound q
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k) (norm_nonneg _)).trans_eq
  rw [mul_pow]
  ring

theorem decreasing_sum [FiniteDimensional ℝ V] {a : (Γ ⧸ P) → ℂ}
    (ha : a ∈ rapidSequences (Γ ⧸ P)) (Λ : AddSubgroup V) :
    RapidlyDecreasing (Λ := Λ) (fun x => ∑ q ∈ A.fibre x, a q) :=
  (rapid_iff_linear _).mp (A.rapid_sum ha Λ)

end AuxiliaryHeight

end Langlands.Stabilization.Ordinary.Spectral
