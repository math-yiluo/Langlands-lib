import Langlands.Endoscopy.CoTempered.JacquetTransport

/-! # The two choices over an empty inducing parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.Setting
open scoped Classical
universe w v j
variable {W : Type w} {S : DerivativeSystem.{w,v} W}

/-- A full derivative at length two taking the inducing member to the empty
parameter. The distinguished Arthur length is one. -/
structure LastStep (T : Setting.{w,v,j} S) (ρ : W) (τ : S.Rep) : Prop where
  criterion : S.Criterion
  one : T.n = 1
  mem : (ρ,2) ∈ T.φ₀
  base : S.deriv ρ 2 T.σ₀ = some τ
  empty : S.param τ = 0

namespace LastStep
variable {T : Setting.{w,v,j} S} {ρ : W} {τ : S.Rep} (J : T.LastStep ρ τ)

include J in
theorem deleted : T.φ₀.filter (· ≠ (ρ,2)) = 0 := by
  have hp := J.criterion.param_deriv _ _ _ _ le_rfl (T.param₀.symm ▸ J.mem) J.base
  simpa [J.empty,T.param₀,lowerBlocks] using hp.symm

include J in
theorem away : ∀ e, (T.b,e) ∉ T.φ₀ := by
  intro e he
  have h : (T.b,e) = (ρ,2) := by
    by_contra h
    have mem : (T.b,e) ∈ T.φ₀.filter (· ≠ (ρ,2)) := Multiset.mem_filter.mpr ⟨he,h⟩
    rw [J.deleted] at mem
    exact Multiset.notMem_zero _ mem
  have hp := T.parity e he
  rw [J.one,snd_eq_of_pair_eq h] at hp
  simp at hp

include J in
theorem succeeds (s : T.Summand) : ∃ σ, S.deriv ρ 2 (T.dual s) = some σ := by
  cases h : S.deriv ρ 2 (T.dual s) with
  | some σ => exact ⟨σ,rfl⟩
  | none =>
    have mem : (ρ,2) ∈ S.param (T.dual s) := (T.mem_param s).mpr (.inl J.mem)
    have hz := (J.criterion.deriv_eq_none_iff _ _ _ le_rfl mem).mp h
    rw [T.restrict s _ _ J.mem] at hz
    have hzero := (J.criterion.deriv_eq_none_iff T.σ₀ ρ 2 le_rfl
      (T.param₀.symm ▸ J.mem)).mpr (by simpa using hz)
    rw [J.base] at hzero
    contradiction

/-- The image of an individual summand on the tempered side. -/
def image (s : T.Summand) : S.Rep := (J.succeeds s).choose

theorem deriv (s : T.Summand) : S.deriv ρ 2 (T.dual s) = some (J.image s) :=
  (J.succeeds s).choose_spec

theorem param (s : T.Summand) : S.param (J.image s) = 0 + Multiset.replicate 2 (T.b,T.n) := by
  have mem : (ρ,2) ∈ S.param (T.dual s) := (T.mem_param s).mpr (.inl J.mem)
  have hf : (Multiset.replicate 2 (T.b,T.n)).filter (· ≠ (ρ,2)) =
      Multiset.replicate 2 (T.b,T.n) := by
    refine Multiset.filter_eq_self.mpr fun x hx h => ?_
    have e : T.n = 2 := snd_eq_of_pair_eq ((Multiset.mem_replicate.mp hx).2.symm.trans h)
    rw [J.one] at e
    contradiction
  rw [J.criterion.param_deriv _ _ _ _ le_rfl mem (J.deriv s), T.param, lowerBlocks,
    Multiset.filter_add,J.deleted,hf,ite_eq_right (by decide),add_zero]

theorem surviving (s : T.Summand) :
    S.gen (J.image s) T.b T.n = S.gen (T.dual s) T.b T.n := by
  apply J.criterion.gen_deriv_other _ _ _ _ le_rfl ((T.mem_param s).mpr (.inl J.mem)) (J.deriv s)
  · exact (T.mem_param s).mpr (.inr rfl)
  · intro he
    have h := snd_eq_of_pair_eq he
    rw [J.one] at h
    contradiction

/-- Derivative images indexed by the original summands. The sign at the
surviving pair separates them, since they agreed on every inducing block. -/
def fiber : Setting.{w,v,j} S where
  φ₀ := 0
  b := T.b
  n := T.n
  n_pos := T.n_pos
  len_pos := by simp
  parity := by simp
  σ₀ := τ
  param₀ := J.empty
  p₀ := fun _ _ => 1
  pairing₀ := by simp
  Summand := T.Summand
  dual := J.image
  param := J.param
  p := fun s => S.cotValue (J.image s)
  pairing := by
    intro s b n _
    rw [DerivativeSystem.cotValue,J.param]
  restrict := by simp
  separate := by
    intro s s' he
    apply T.separate
    intro b n h
    rcases T.mem_φ.mp h with hold | hgl
    · exact (T.restrict s b n hold).trans (T.restrict s' b n hold).symm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hgl
      rw [← J.surviving, ← J.surviving]
      exact he _ _ (by simp)
  IsHNT := T.IsHNT

/-- At length one the lower chain has no steps and the two old choices
supply the branch over the empty parameter. -/
theorem inputs (I : T.Inputs) : J.fiber.Inputs where
  upper := by simp [fiber]
  lower := by
    intro s _ _
    have he : (J.fiber.n - J.fiber.dLow) / 2 = 0 := by
      have hn : J.fiber.n = 1 := J.one
      omega
    rw [he,DerivativeSystem.chain_zero]
    simp
  branch := fun h _ => I.branch h J.away

end LastStep
end Langlands.Endoscopy.CoTempered.Setting
