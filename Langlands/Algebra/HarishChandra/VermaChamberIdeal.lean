import Langlands.Algebra.HarishChandra.VermaWallIdeal
import Langlands.Algebra.HarishChandra.LeviComponentFacts
import Langlands.Algebra.HarishChandra.RegularReflectionOrbit

/-! # Mirror Verma quotients in the antidominant chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.UniversalEnveloping LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (B : WeightBasis H) {X X' : H} {α : H →ₗ[ℂ] ℂ} {e f : L} {h : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The subspace with specified weights is spanned by the corresponding basis vectors. -/
theorem WeightBasis.span_of_weights (p : (H → ℂ) → Prop) [DecidablePred p] :
    (⨆ χ, ⨆ _ : p χ, (weightSpace L χ : Submodule ℂ L)) =
      Submodule.span ℂ (B.b '' ↑(Finset.univ.filter fun i => p (B.w i))) := by
  apply le_antisymm
  · refine iSup₂_le fun χ hχ x hx => ?_
    rw [← B.b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    rwa [weight_eq_of_basis_repr_ne_zero B.b (fun i => ⇑(B.w i)) B.mem hx
      (Finsupp.mem_support_iff.mp hi)]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (⇑(B.w i))
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hi).2 (B.mem i))

/-- The common positive roots give zero trace at the crossed coroot. -/
theorem WeightBasis.rho_apply_wallCrossing (hC : IsSplitCartan H)
    (W : WallCrossing X X' α e f h) : B.rho X h = 1 := by
  classical
  let V := commonPositiveSubmodule X X'
  have he : Set.MapsTo (ad ℂ L e) V V := by
    dsimp [V]
    rw [commonPositiveSubmodule_comm]
    exact fun _ hx => W.symm.lie_f_mem hC hx
  have hf : Set.MapsTo (ad ℂ L f) V V := fun _ hx => W.lie_f_mem hC hx
  have hh : Set.MapsTo (ad ℂ L (h : L)) V V := by
    rw [← W.lie_ef, LieHom.map_lie, Ring.lie_def]
    exact fun _ hx => V.sub_mem (he (hf hx)) (hf (he hx))
  have heq : (ad ℂ L (h : L)).restrict hh =
      (ad ℂ L e).restrict he * (ad ℂ L f).restrict hf -
      (ad ℂ L f).restrict hf * (ad ℂ L e).restrict he := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ad ℂ L (h : L) (x : L) = ad ℂ L e (ad ℂ L f x) - ad ℂ L f (ad ℂ L e x)
    rw [← W.lie_ef, LieHom.map_lie, Ring.lie_def]
    rfl
  have ht := trace_restrict_span_eigen (V := V) B.b (fun i => B.w i h) (ad ℂ L (h : L))
    (fun i => (mem_weightSpace _ _).mp (B.mem i) h) _
    (B.span_of_weights (fun χ => 0 < (χ X).re ∧ 0 < (χ X').re)) hh
  rw [heq, map_sub, LinearMap.trace_mul_comm, sub_self] at ht
  obtain ⟨a, ha⟩ := B.exists_index W.weightSpace_alpha_ne_bot
  have ha' : B.w a = α := LinearMap.coe_injective ha
  let S := Finset.univ.filter (fun i => 0 < (B.w i X).re)
  have hS : a ∈ S := by simp [S, ha', W.pos]
  have hdiff : S.erase a = Finset.univ.filter
      (fun i => 0 < (B.w i X).re ∧ 0 < (B.w i X').re) := by
    ext i
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hia, hi⟩
      have hn := B.ne_zero_of_re_ne_zero hi.ne'
      refine ⟨hi, (W.adj _ hn (B.weightSpace_ne_bot i) (fun hp =>
        hia (B.line' i a hn (hp.trans ha.symm))) ?_).mp hi⟩
      intro hn'
      change 0 < ((⇑(B.w i)) X).re at hi
      rw [hn', Pi.neg_apply, Complex.neg_re] at hi
      linarith [W.pos]
    · rintro ⟨hi, hi'⟩
      exact ⟨by rintro rfl; rw [ha'] at hi'; exact lt_asymm W.neg hi', hi⟩
  rw [rho, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.add_sum_erase S _ hS,
    hdiff, ← ht, ha', W.apply_h, smul_eq_mul]
  norm_num

namespace WeightBasis

private theorem neg_of_step {Y : H} (W : WallCrossing X Y α e f h)
    (hc : (B.crossings Y X').card + 1 = (B.crossings X X').card) : (α X').re < 0 := by
  by_contra hn
  suffices B.crossings X X' ⊆ B.crossings Y X' by
    have := Finset.card_le_card this
    omega
  intro a ha
  simp only [crossings, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  refine ⟨(W.adj _ (B.ne_zero_of_re_ne_zero ha.1.ne') (B.weightSpace_ne_bot a) ?_ ?_).mp ha.1,
    ha.2⟩
  · intro heq
    rw [LinearMap.coe_injective heq] at ha
    exact hn ha.2
  · intro heq
    have ht := ha.1
    change 0 < ((⇑(B.w a)) X).re at ht
    rw [heq, Pi.neg_apply, Complex.neg_re] at ht
    linarith [W.pos]

variable [FiniteDimensional ℂ L]

private theorem proper_of_generic (hC : IsSplitCartan H) (hX' : IsRealRegular H X')
    (Λ : H →ₗ[ℂ] ℂ) (hΛ : ∀ i : ReflectionRoot H, (i.root X').re < 0 → 0 ≤ (Λ i.coroot).re)
    (I : Submodule ℂ U) (hl : ∀ a ∈ I, ∀ b : U, b*a ∈ I) (hr : ∀ a ∈ I, ∀ b : U, a*b ∈ I) :
    ∀ (N : ℕ) (X : H), IsRealRegular H X → B.IsGeneric X X' → (B.crossings X X').card = N →
      1 ∉ I ⊔ vermaIdeal H X (Λ + B.rho X) → 1 ∉ I ⊔ vermaIdeal H X' (Λ + B.rho X') := by
  intro N
  induction N with
  | zero =>
    intro X hX _ hN h₁
    have hiff := B.iff_of_crossings_eq_empty hC hX hX' (Finset.card_eq_zero.mp hN)
    rwa [← B.vermaIdeal_eq_of_iff hiff, ← B.rho_eq_of_iff hiff]
  | succ N ih =>
    intro X hX hgen hN h₁
    obtain ⟨Y, α, e, f, h, W, hY, hgenY, hc⟩ :=
      B.exists_step hC hX hX' hgen (Finset.card_pos.mp (by omega))
    have hp : 0 ≤ (Λ h).re := hΛ ⟨α, h, W.apply_h, e, f, W.mem_e, W.mem_f, W.lie_ef⟩
      (B.neg_of_step W hc)
    have hn : ∀ m : ℕ, (Λ + B.rho X) h ≠ -(m : ℂ) := by
      intro m hm
      have he := congrArg Complex.re hm
      rw [LinearMap.add_apply, B.rho_apply_wallCrossing hC W, Complex.add_re,
        Complex.one_re, Complex.neg_re, Complex.natCast_re] at he
      linarith [Nat.cast_nonneg (α := ℝ) m]
    apply ih Y hY hgenY (by omega)
    have hv := W.one_not_mem_sup_vermaIdeal hC hX (Λ + B.rho X) hn I hl hr h₁
    rwa [← B.rho_sub_rho_of_wallCrossing W, add_sub_assoc, sub_sub_cancel] at hv

/-- Properness modulo a two-sided ideal persists on moving the positive system to
one for which the real part of the shifted parameter is antidominant. -/
theorem proper_antidominant (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (hX' : IsRealRegular H X') (Λ : H →ₗ[ℂ] ℂ)
    (hΛ : ∀ i : ReflectionRoot H, (i.root X').re < 0 → 0 ≤ (Λ i.coroot).re)
    (I : Submodule ℂ U) (hl : ∀ a ∈ I, ∀ b : U, b*a ∈ I) (hr : ∀ a ∈ I, ∀ b : U, a*b ∈ I)
    (h₁ : 1 ∉ I ⊔ vermaIdeal H X (Λ + B.rho X)) : 1 ∉ I ⊔ vermaIdeal H X' (Λ + B.rho X') := by
  obtain ⟨Y, hY, hiff, hgen⟩ := B.exists_generic hC hX hX'
  have hp : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re := by
    intro i hi
    apply hΛ
    obtain ⟨a, ha⟩ := B.exists_index i.weightSpace_ne_bot
    rw [← LinearMap.coe_injective ha] at hi ⊢
    exact lt_of_le_of_ne (not_lt.mp (mt (hiff a).mpr (not_lt.mpr hi.le)))
      (B.re_ne_zero hX' (B.ne_zero_of_re_ne_zero hi.ne))
  have := B.proper_of_generic hC hY Λ hp I hl hr _ X hX hgen rfl h₁
  rwa [B.vermaIdeal_eq_of_iff hiff, B.rho_eq_of_iff hiff] at this

end WeightBasis

end Langlands.Algebra.HarishChandra
