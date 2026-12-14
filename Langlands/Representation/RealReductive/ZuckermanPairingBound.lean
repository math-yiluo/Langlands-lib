import Langlands.Representation.RealReductive.ZuckermanPairingReversal
import Langlands.Representation.RealReductive.ZuckermanWeightPositivity

/-! # Dimension bounds by successive pairs of opposite weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.CochainFamily

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A : Type*} [AddCommGroup A]

/-- Sum over all sublists of paired weights, with each pair contributing
weights zero twice and each of the two opposite weights once. -/
def pairedSum (α : I → A) (d : A → ℤ) : List I → A → ℤ
  | [], χ => d χ
  | i :: l, χ => pairedSum α d l (χ + α i) + pairedSum α d l (χ - α i) + 2 * pairedSum α d l χ

/-- Signed sum with one choice from each pair of opposite weights. -/
def pairedDifference (α : I → A) (n : A → ℤ) : List I → A → ℤ
  | [], χ => n χ
  | i :: l, χ => pairedDifference α n l (χ + α i) - pairedDifference α n l (χ - α i)

variable {L V M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ L}

/-- Ordered arguments from an indexed family of pairs. -/
def pairArgs (X Y : I → L) (l : List I) := l.flatMap fun i => [X i, Y i]

local notation "C" => CochainFamily L V

/-- The Lie derivative has a specified weight in every degree. -/
def HasWeight (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {s : LieSubalgebra ℂ L}
    (χ : s →ₗ[ℂ] ℂ) (f : C) : Prop := ∀ H : s, deriv π H f = χ H • f

namespace HasWeight

variable {χ : s →ₗ[ℂ] ℂ} {f g : CochainFamily L V}

theorem contract (hf : HasWeight π χ f) {X : L} {α : s →ₗ[ℂ] ℂ}
    (hX : ∀ H : s, ⁅(H : L), X⁆ = α H • X) : HasWeight π (χ + α) (ins X f) := by
  intro H
  have h := ins_deriv π H X f
  rw [hf, map_smul, hX, ins_smul] at h
  rw [LinearMap.add_apply, add_smul]
  exact (eq_sub_iff_add_eq.mp h).symm

theorem add (hf : HasWeight π χ f) (hg : HasWeight π χ g) : HasWeight π χ (f + g) := by
  intro H
  rw [map_add, hf H, hg H, smul_add]

theorem sub (hf : HasWeight π χ f) (hg : HasWeight π χ g) : HasWeight π χ (f - g) := by
  intro H
  rw [map_sub, hf H, hg H, smul_sub]

theorem constant (hf : HasWeight π χ f) : f 0 Fin.elim0 ∈ lieHomWeightSpace π χ := by
  rw [mem_lieHomWeightSpace]
  intro H
  have h := congrArg (fun g : C => g 0 Fin.elim0) (hf H)
  change deriv π H f 0 Fin.elim0 = χ H • f 0 Fin.elim0 at h
  simpa only [deriv_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using h

end HasWeight

private def twiceCodim (U : Submodule ℂ M) : ℤ :=
  2 * ((finrank ℂ M : ℤ) - finrank ℂ U)

private theorem twiceCodim_inf (U T : Submodule ℂ M) :
    twiceCodim (U ⊓ T) ≤ twiceCodim U + twiceCodim T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U T
  have hle := Submodule.finrank_le (U ⊔ T)
  unfold twiceCodim
  omega

private theorem subspace_pullback {N : Type*} [AddCommGroup N] [Module ℂ N]
    [FiniteDimensional ℂ N] (T : M →ₗ[ℂ] N) (Q : N → ℝ) (n : ℤ) (hp : PositiveBound Q n) :
    ∃ U : Submodule ℂ M, twiceCodim U ≤ (finrank ℂ N : ℤ) - n ∧
      ∀ x ∈ U, T x ≠ 0 → 0 < Q (T x) := by
  obtain ⟨S, hS, hd⟩ := hp
  let p := S.mkQ.comp T
  refine ⟨LinearMap.ker p, ?_, fun x hx => hS _ ((Submodule.Quotient.mk_eq_zero S).mp hx)⟩
  have he := p.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range p)
  have hq := Submodule.finrank_quotient_add_finrank S
  unfold twiceCodim
  omega

private theorem combine (σ : L →ₗ⋆[ℂ] L) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (X Y : L) (hX : σ X = Y) (hY : σ Y = X) (l : List L) (f : C) (a : ℤ)
    (hx : 0 ≤ a * reversedValue σ B l (ins X f) ∧
      (a * reversedValue σ B l (ins X f) = 0 → VanishesOn l (ins X f)))
    (hy : 0 ≤ (-a : ℤ) * reversedValue σ B l (ins Y f) ∧
      ((-a : ℤ) * reversedValue σ B l (ins Y f) = 0 → VanishesOn l (ins Y f)))
    (hm : 0 ≤ a * reversedValue σ B l (f - ins Y (ins X f)) ∧
      (a * reversedValue σ B l (f - ins Y (ins X f)) = 0 → VanishesOn l (f - ins Y (ins X f))))
    (hp : 0 ≤ (-a : ℤ) * reversedValue σ B l (f + ins Y (ins X f)) ∧
      ((-a : ℤ) * reversedValue σ B l (f + ins Y (ins X f)) = 0 → VanishesOn l (f + ins Y (ins X f)))) :
    0 ≤ a * reversedValue σ B (X :: Y :: l) f ∧
      (a * reversedValue σ B (X :: Y :: l) f = 0 → VanishesOn (X :: Y :: l) f) := by
  rw [reversedValue_pair σ B X Y hX hY]
  simp only [Int.cast_neg] at hy hp
  constructor
  · linarith only [hx.1, hy.1, hm.1, hp.1]
  intro he
  have hh := VanishesOn.of_add_sub (hp.2 (by linarith only [hx.1, hy.1, hm.1, hp.1, he]))
    (hm.2 (by linarith only [hx.1, hy.1, hm.1, hp.1, he]))
  rw [VanishesOn, VanishesOn, VanishesOn]
  exact ⟨⟨hh.1, hy.2 (by linarith only [hx.1, hy.1, hm.1, hp.1, he])⟩,
    hx.2 (by linarith only [hx.1, hy.1, hm.1, hp.1, he]), hh.2⟩

variable (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L)
  (σ : L →ₗ⋆[ℂ] L) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
  (X Y : I → L) (α : I → s →ₗ[ℂ] ℂ) (n : (s →ₗ[ℂ] ℂ) → ℤ)
  (hX : ∀ i, σ (X i) = Y i) (hY : ∀ i, σ (Y i) = X i)
  (hx : ∀ i (H : s), ⁅(H : L), X i⁆ = α i H • X i)
  (hy : ∀ i (H : s), ⁅(H : L), Y i⁆ = (-α i) H • Y i)
  (hfin : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))
  (hb : ∀ (χ : s →ₗ[ℂ] ℂ) (a : ℤ), a = 1 ∨ a = -1 →
    PositiveBound (fun v : lieHomWeightSpace π χ => a * (B v.val v.val).re) (a * n χ))

include hX hY hx hy hfin hb in
private theorem estimate (l : List I) (χ : s →ₗ[ℂ] ℂ) (a : ℤ) (ha : a = 1 ∨ a = -1)
    (F : M →ₗ[ℂ] CochainFamily L V) (hF : ∀ x, HasWeight π χ (F x)) :
    ∃ U : Submodule ℂ M,
      twiceCodim U ≤ pairedSum α (fun ψ => finrank ℂ (lieHomWeightSpace π ψ)) l χ -
        a * pairedDifference α n l χ ∧
      ∀ x ∈ U, 0 ≤ a * reversedValue σ B (pairArgs X Y l) (F x) ∧
        (a * reversedValue σ B (pairArgs X Y l) (F x) = 0 → VanishesOn (pairArgs X Y l) (F x)) := by
  induction l generalizing χ a F with
  | nil =>
    let := hfin χ
    let T : M →ₗ[ℂ] lieHomWeightSpace π χ := {
      toFun x := ⟨F x 0 Fin.elim0, (hF x).constant⟩
      map_add' x y := Subtype.ext (congrArg (fun g : C => g 0 Fin.elim0) (map_add F x y))
      map_smul' c x := Subtype.ext (congrArg (fun g : C => g 0 Fin.elim0) (map_smul F c x)) }
    obtain ⟨U, hd, hu⟩ := subspace_pullback T _ _ (hb χ a ha)
    refine ⟨U, hd, fun x h => ?_⟩
    change 0 ≤ a * reversedValue σ B [] (F x) ∧ (a * reversedValue σ B [] (F x) = 0 →
      VanishesOn [] (F x))
    rw [reversedValue_nil, VanishesOn]
    by_cases hz : T x = 0
    · have he : F x 0 Fin.elim0 = 0 := congrArg Subtype.val hz
      simp [he]
    exact ⟨(hu x h hz).le, fun he => ((hu x h hz).ne' he).elim⟩
  | cons i l ih =>
    have ha' : -a = 1 ∨ -a = -1 := by omega
    let D := (ins (Y i)).comp ((ins (X i)).comp F)
    have hd (x : M) : HasWeight π χ (D x) := by
      have h := ((hF x).contract (hx i)).contract (hy i)
      rwa [add_neg_cancel_right] at h
    obtain ⟨U, hU, hu⟩ := ih (χ + α i) a ha ((ins (X i)).comp F) (fun x => (hF x).contract (hx i))
    obtain ⟨T, hT, ht⟩ := ih (χ - α i) (-a) ha' ((ins (Y i)).comp F)
      (fun x => by rw [sub_eq_add_neg]; exact (hF x).contract (hy i))
    obtain ⟨S, hS, hs⟩ := ih χ a ha (F - D) (fun x => (hF x).sub (hd x))
    obtain ⟨P, hP, hp⟩ := ih χ (-a) ha' (F + D) (fun x => (hF x).add (hd x))
    refine ⟨(U ⊓ T) ⊓ (S ⊓ P), ?_, fun x h => ?_⟩
    · rw [pairedSum, pairedDifference]
      linarith only [twiceCodim_inf (U ⊓ T) (S ⊓ P), twiceCodim_inf U T, twiceCodim_inf S P,
        hU, hT, hS, hP]
    · exact combine σ B _ _ (hX i) (hY i) (pairArgs X Y l) (F x) a
        (hu x h.1.1) (ht x h.1.2) (hs x h.2.1) (hp x h.2.2)

include hX hY hx hy hfin hb in
/-- A signed dimension bound for a family of horizontal cochains of weight zero
whose total dimension is the sum over all sublists of paired weights. -/
theorem positiveBound_reversed (l : List I)
    (hl : s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ pairArgs X Y l} = ⊤)
    (F : M →ₗ[ℂ] CochainFamily L V) (hi : Function.Injective F)
    (hhor : ∀ x, ∀ H ∈ s, ins H (F x) = 0) (hF : ∀ x, HasWeight π (0 : s →ₗ[ℂ] ℂ) (F x))
    (hd : (finrank ℂ M : ℤ) = pairedSum α (fun ψ => finrank ℂ (lieHomWeightSpace π ψ)) l 0) :
    PositiveBound (fun x => reversedValue σ B (pairArgs X Y l) (F x))
      (pairedDifference α n l 0) := by
  obtain ⟨U, hu, hp⟩ := estimate π s σ B X Y α n hX hY hx hy hfin hb l 0 1 (Or.inl rfl) F hF
  rw [← hd, one_mul] at hu
  refine ⟨U, ?_, by unfold twiceCodim at hu; omega⟩
  intro x hx' hn
  have h := hp x hx'
  rw [Int.cast_one, one_mul] at h
  exact lt_of_le_of_ne h.1 (fun he => hn (hi (((h.2 he.symm).eq_zero (hhor x) hl).trans
    (map_zero F).symm)))

end Langlands.RealReductive.Zuckerman.CochainFamily
