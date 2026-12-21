import Langlands.Stabilization.Descent.NonstandardSplitting
import Langlands.Endoscopy.Nonstandard.DualCenterKernelProof
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-! # Counting the two composite kernels in nonstandard splitting -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.Nonstandard

private theorem compositeKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) (hf : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  let p : (g.comp f).ker →* g.ker :=
    (f.comp (g.comp f).ker.subtype).codRestrict g.ker (fun x => x.property)
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  let e : p.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
      invFun := fun x => ⟨⟨x.val, by
        change g (f x.val) = 1
        rw [MonoidHom.mem_ker.mp x.property, map_one]⟩,
        Subtype.ext (MonoidHom.mem_ker.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Subgroup.card_ker_mul_card_of_surjective hp, Nat.card_congr e]

private theorem productKernel {U : Type*} [Fintype U] {B : U → Type*} [∀ v, Group (B v)]
    (g : ∀ v, B v →* B v) :
    Nat.card (MonoidHom.piMap g).ker = ∏ v, Nat.card (g v).ker := by
  let e : (MonoidHom.piMap g).ker ≃ (∀ v, (g v).ker) :=
    { toFun := fun x v => ⟨x.val v, congrFun (MonoidHom.mem_ker.mp x.property) v⟩
      invFun := fun x => ⟨fun v => (x v).val, funext fun v => (x v).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_pi

private theorem kernelSquare {A : Type*} [Group A] {U : Type*} [Fintype U]
    {B : U → Type*} [∀ v, Group (B v)]
    (q₂ q₁ : A →* (∀ v, B v)) (f : A →* A) (g : ∀ v, B v →* B v)
    (hq : Function.Surjective q₂) (hf : Function.Surjective f)
    (comm : ∀ z v, g v (q₂ z v) = q₁ (f z) v) :
    Nat.card q₂.ker * (∏ v, Nat.card (g v).ker) = Nat.card f.ker * Nat.card q₁.ker := by
  have eq : (MonoidHom.piMap g).comp q₂ = q₁.comp f :=
    MonoidHom.ext fun z => funext (comm z)
  rw [← productKernel, ← compositeKernel q₂ _ hq, eq, compositeKernel f _ hf]

/-- Squaring uses the same centre with all scales set to one. -/
private theorem squareIsogeny {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) :
    Function.Surjective (powMonoidHom (α := ↥D.fixedCenter) 2) ∧
    Nat.card (powMonoidHom (α := ↥D.fixedCenter) 2).ker = 2 ^ D.rank := by
  classical
  let E : DualCenterData Γ I Ω := { D with b := fun _ => 1, positive := fun _ => zero_lt_one }
  let S : E.Clearing := ⟨2, by decide, fun _ => 2, fun _ => by simp [E]⟩
  have h := DualCenterData.kernel E S
  have he : S.jHat = powMonoidHom (α := ↥D.fixedCenter) 2 := by
    apply MonoidHom.ext
    intro x
    exact Subtype.ext (funext fun _ => rfl)
  unfold DualCenterData.KernelStatement at h
  rw [he] at h
  refine ⟨h.1, h.2.2.trans ?_⟩
  change (∏ _ : ↥(D.leviᶜ), (2 : ℕ)) = _
  rw [Finset.prod_const, Finset.card_univ]
  rfl

/-- The kernel and measure-ratio equalities of MW VII.9.4, (3) and (2). -/
theorem nonstandardSplitting : NonstandardSplittingStatement := by
  intro Γ I Ω _ _ _ _ D N U _ H J Ψ _ _ _ _ L P q₂ q₁ hn hq hfin comm
  have k := DualCenterData.kernel D N
  have t (v : U) := DualCenterData.kernel (L v) (P v)
  have surj : Function.Surjective q₁ := by
    intro y
    choose z hz using fun v => (t v).1 (y v)
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨N.jHat x, funext fun v => (comm x v).symm.trans (hz v)⟩
  have count := kernelSquare q₂ q₁ N.jHat (fun v => (P v).jHat) hq k.1 comm
  have pos₂ : 0 < Nat.card q₂.ker := Nat.card_pos
  have pos₁ : 0 < Nat.card q₁.ker := by
    have pos : 0 < Nat.card N.jHat.ker * Nat.card q₁.ker := by
      rw [← count]
      exact Nat.mul_pos pos₂ (Finset.prod_pos fun v _ =>
        Nat.card_pos_iff.mpr ⟨inferInstance, (t v).2.1⟩)
    exact Nat.pos_of_mul_pos_left pos
  have rank : D.rank = ∑ v, (L v).rank := by
    have h := kernelSquare q₂ q₂ (powMonoidHom 2) (fun _ => powMonoidHom 2)
      hq (squareIsogeny D).1 (fun z v => (congrFun (map_pow q₂ z 2) v).symm)
    simp_rw [(squareIsogeny D).2, fun v => (squareIsogeny (L v)).2,
      Finset.prod_pow_eq_pow_sum] at h
    rw [mul_comm _ (Nat.card q₂.ker)] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_left pos₂ h.symm)
  have weighted : (Nat.card q₂.ker : ℚ) * (∏ v, (P v).coefficient) =
      N.coefficient * Nat.card q₁.ker := by
    simp only [DualCenterData.Clearing.coefficient, hn, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← rank]
    rw [mul_left_comm, ← Nat.cast_prod, ← Nat.cast_mul, count, Nat.cast_mul, mul_assoc]
  refine ⟨surj, (Nat.card_pos_iff.mp pos₁).2, rank, weighted, ?_⟩
  intro d
  have h := congrArg (fun x : ℚ => (x : ℝ)) weighted
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_natCast] at h
  have h₁ : (Nat.card q₁.ker : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos₁).ne'
  have h₂ : (Nat.card q₂.ker : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos₂).ne'
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff h₁ h₂]
  rw [mul_assoc, mul_comm _ (Nat.card q₂.ker : ℝ), h]
  ring

end Langlands.Stabilization.Descent
