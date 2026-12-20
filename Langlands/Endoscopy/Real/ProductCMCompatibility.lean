import Langlands.Endoscopy.Real.ProductCMCharacter

/-! # Compatibility of the CM angular prescription with the local sign correction -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Global.CompletionPadic IsDedekindDomain
open NumberField (IsCMField)

universe u v w

private theorem order_factor {G : Type*} [Group G] [TopologicalSpace G]
    (d f : G →* Multiplicative ℤ) (hd : IsCompact (d.ker : Set G))
    (hf : Continuous f) (t : G) (ht : (d t).toAdd = 1) (x : G) :
    (f x).toAdd = (d x).toAdd * (f t).toAdd := by
  have hker (y : G) (hy : y ∈ d.ker) : f y = 1 := by
    apply IsOfFinOrder.eq_one'
    apply finite_powers.mp
    refine (hd.image hf).finite_of_discrete.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨y ^ n, d.ker.pow_mem hy n, map_pow f y n⟩
  have hx : x / t ^ (d x).toAdd ∈ d.ker := by
    rw [MonoidHom.mem_ker, map_div, map_zpow, div_eq_one]
    apply Multiplicative.toAdd.injective
    simp [ht]
  have he := hker _ hx
  rw [map_div, map_zpow, div_eq_one] at he
  rw [he]
  simp

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Field E] [NumberField E]
  {p : FinitePlace K} {q : FinitePlace E} {A : Plane (FiniteCompletion E q)}
  (N : A.Norm (FiniteCompletion K p))

namespace Plane.Norm

/-- Order comparison for quadratic characters. Only evenness on the fixed subgroup
is needed, so this also works without an orientation on the base order. -/
theorem odd_factor (he : ∀ x, A.conj x = x → Even ((topologicalData q).ord x)) :
    ∃ k : ℤ, Odd k ∧ ∀ y, (topologicalData p).ord (N.map y) =
      (topologicalData q).ord y * k := by
  obtain ⟨t, ht, ht'⟩ := (topologicalData q).ord_surjective_nonzero 1
  let u := Units.mk0 t ht
  let k := (topologicalData p).ord (N.map u)
  have h (y) : (topologicalData p).ord (N.map y) = (topologicalData q).ord y * k :=
    order_factor (topologicalData q).orderHom ((topologicalData p).orderHom.comp N.map.toMonoidHom)
      (LocalClassField.WeilReciprocityExistence.orderHom_continuous_isCompact_ker
        (padicField q) (topologicalData q)).2
      ((LocalClassField.WeilReciprocityExistence.orderHom_continuous_isCompact_ker
        (padicField p) (topologicalData p)).1.comp N.map.continuous) u ht' y
  refine ⟨k, ?_, h⟩
  obtain ⟨z, hz, hz'⟩ := (topologicalData p).ord_surjective_nonzero 1
  let x := Units.mk0 z hz
  obtain ⟨m, hm⟩ := he (N.incl x) ((N.fixed _).mpr ⟨x, rfl⟩)
  have hx := h (N.incl x)
  rw [N.map_incl, sq, Units.val_mul, (topologicalData p).ord_mul x.ne_zero x.ne_zero,
    show (topologicalData p).ord (x : FiniteCompletion K p) = 1 from hz', hm, add_mul] at hx
  have ho : Odd (m * k) := by rw [show m * k = 1 by omega]; exact odd_one
  exact (Int.odd_mul.mp ho).2

theorem orderCharacter_map (he : ∀ x, A.conj x = x → Even ((topologicalData q).ord x))
    {a : ℂˣ} (ha : a ^ 2 = 1) (y : (FiniteCompletion E q)ˣ) :
    orderCharacter p a (N.map y) = orderCharacter q a y := by
  obtain ⟨k, ⟨r, hr⟩, hk⟩ := N.odd_factor he
  rw [orderCharacter_apply, orderCharacter_apply, hk, mul_comm, zpow_mul, hr, zpow_add,
    zpow_mul, zpow_ofNat, ha, one_zpow, zpow_one, one_mul]

end Plane.Norm

namespace CM

open Global.AdelicFunctoriality Global.CMHalfWeight Global.Harris.CMFiniteRealCharacterExtension
  ClassFieldTheory.Global

namespace Axis

variable [IsCMField E] (B : Axis E)

private theorem exists_action :
    ∃ σ : FiniteCompletion E B.w ≃+* FiniteCompletion E B.w,
      (∀ x, σ (finiteIdeleProjection E B.w x) =
        (finiteIdeleProjection E B.w (ideleConj x) : FiniteCompletion E B.w)) ∧
      ∀ a, ideleConj (finiteIdeleInclusion E B.w a) =
        finiteIdeleInclusion E B.w (Units.map σ.toMonoidHom a) := by
  let P (v : FinitePlace E) :=
    ∃ σ : FiniteCompletion E v ≃+* FiniteCompletion E B.w,
      (∀ x, σ (finiteIdeleProjection E v x) =
        (finiteIdeleProjection E B.w (ideleConj x) : FiniteCompletion E B.w)) ∧
      ∀ a, ideleConj (finiteIdeleInclusion E v a) =
        finiteIdeleInclusion E B.w (Units.map σ.toMonoidHom a)
  have h : P (finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv B.w) :=
    ⟨finiteCompletionEquiv (IsCMField.complexConj E).toRingEquiv B.w, fun _ => rfl,
      ideleEquiv_ofAdicCompletion (IsCMField.complexConj E).toRingEquiv B.w⟩
  rw [B.fixed] at h
  exact h

/-- The completion at the selected place with its induced conjugation and
the image of the global anti-invariant element. -/
def plane : Plane (FiniteCompletion E B.w) where
  σ := B.exists_action.choose
  invol := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let a := Units.mk0 x hx
    have h := B.exists_action.choose_spec.1
    have he := h (ideleConj (finiteIdeleInclusion E B.w a))
    rw [← h, ideleConj_ideleConj, finiteIdeleProjection_inclusion] at he
    exact he
  axis := finiteIdeleProjection E B.w (diagonalUnits E B.b)
  neg := by
    rw [B.exists_action.choose_spec.1]
    have he := ideleConjugationRatio_diagonal B.b
    rw [B.anti] at he
    change diagonalUnits E B.b / ideleConj (diagonalUnits E B.b) = _ at he
    have hv := congrArg (fun x => (finiteIdeleProjection E B.w x : FiniteCompletion E B.w))
      (div_eq_iff_eq_mul.mp he)
    simp only [map_mul, Units.val_mul] at hv
    rw [show (finiteIdeleProjection E B.w (diagonalUnits E (-1)) : FiniteCompletion E B.w) = -1 by
      change algebraMap E (FiniteCompletion E B.w) (-1) = _
      simp, neg_one_mul] at hv
    rw [hv, neg_neg]

theorem even_fixed (a : (FiniteCompletion E B.w)ˣ) (ha : B.plane.conj a = a) :
    Even ((topologicalData B.w).ord a) := by
  have hc : ideleConj (finiteIdeleInclusion E B.w a) = finiteIdeleInclusion E B.w a :=
    (B.exists_action.choose_spec.2 a).trans (congrArg (finiteIdeleInclusion E B.w) ha)
  have h := B.even (finiteIdeleInclusion E B.w a) (div_eq_one.mpr hc.symm)
  rw [finiteIdeleProjection_inclusion] at h
  exact h

theorem odd_norm (M : B.plane.Norm (FiniteCompletion K p)) :
    Odd ((topologicalData p).ord (M.map B.plane.axis)) := by
  obtain ⟨k, hk, h⟩ := M.odd_factor B.even_fixed
  rw [h]
  exact Odd.mul B.odd hk

end Axis

variable {s : Shape} {D : RealData.{w} s} (P : Problem D) (u₀ : InfinitePlace K)
  (e : InfinitePlace E ≃ InfinitePlace K) (n : ℕ) (i : s.I)

/-- The distinguished plane keeps its given weight. Each other plane receives
its common scaled weight. The angular coordinate is the ratio of a complex
number to its conjugate. -/
def exponents (a : InfinitePlace E) : ℕ :=
  if e a = u₀ then P.initial i / 2 else P.scaled n i / 2

theorem sum_exponents : (∑ a, exponents P u₀ e n i a) =
    P.initial i / 2 + Fintype.card (Away u₀) * (P.scaled n i / 2) := by
  rw [← e.symm.sum_comp (exponents P u₀ e n i), Fintype.sum_eq_add_sum_subtype_ne _ u₀]
  simp only [exponents, e.apply_symm_apply, ↓reduceIte,
    show ∀ v : Away u₀, v.val ≠ u₀ from fun v => v.property, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

variable {P u₀ n i} {T : CentralTests s K}

theorem sign_eq (h : Balanced P u₀ T n) (hi : s.kind i = .orthogonal) :
    sign (exponents P u₀ e n i) = T.finitePart i (T.diagonalMinus hi) := by
  rw [sign, sum_exponents, balanced_iff.mp h]
  simp only [CentralTests.required, CentralTests.diagonalMinus, MonoidHom.coe_mk, OneHom.coe_mk,
    Finset.prod_const, Finset.card_univ, pow_add, mul_inv, ← inv_pow, inv_neg, inv_one, ← pow_mul]
  rw [Nat.mul_comm (Fintype.card (Away u₀))]

variable [IsCMField E] (B : Axis E) (M : B.plane.Norm (FiniteCompletion K p))

local instance (q : FinitePlace E) : NeZero (2 : FiniteCompletion E q) := by
  constructor
  simpa only [map_ofNat] using (map_ne_zero (algebraMap E (FiniteCompletion E q))).mpr (two_ne_zero : (2 : E) ≠ 0)

theorem globalize_balanced (ht : NumberField.Units.torsionOrder E = 2)
    (h : Balanced P u₀ T n) (hi : s.kind i = .orthogonal) (hs : T.Signs hi) :
    ∃ χ : HeckeCharacter E, Realized (exponents P u₀ e n i) B χ ∧
      (∀ y, χ.finiteComponent B.w y = T.correction hi M (B.plane.ratio y)) ∧
      ∀ z, T.correction hi M (T.localization hi B.plane hs z) = T.finitePart i z := by
  obtain ⟨χ, hχ⟩ := globalize (exponents P u₀ e n i) B ht
  refine ⟨χ, hχ, ?_, T.correction_restrict hi M hs (B.odd_norm M)⟩
  intro y
  rw [hχ.selected, sign_eq e h hi, T.correction_ratio,
    M.orderCharacter_map B.even_fixed (T.value_sq hi)]

end CM
end Langlands.Endoscopy.Real.ProductGlobalization
