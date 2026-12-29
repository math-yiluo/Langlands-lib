import Langlands.Stabilization.Geometric.Descent.ParameterWeyl

/-! # The twist action on the fibre of Weyl classes -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.ProfiniteCohomology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter.WeylData

variable {F : Type} [Field F] [NumberField F] {A B T : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
  [IsSmoothRep A] [IsSmoothRep B] {W : Type} [Group W] [DistribMulAction W T]
  {j : B ⟶ T} (P : WeylData j W) (f : A ⟶ B)

/-- The image of Weyl shifts in the twist group, in additive notation. -/
def shifts : AddSubgroup (twists f) := (P.shift f).toAdditive.range

/-- Project a parameter modulo the shifts, still allowing nonliftable parameters. -/
def project := QuotientAddGroup.mk' ((P.shifts f).map (twists f).subtype)

theorem project_eq (x y : B ⧸ ambient f) : P.project f y = P.project f x ↔
    ∃ w : P.representatives, (P.shift f w).toAdd.val = y - x := by
  rw [← sub_eq_zero, ← map_sub]
  change ((y - x : B ⧸ ambient f) : _ ⧸ (P.shifts f).map (twists f).subtype) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, h⟩
    exact ⟨w.toMul, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(P.shift f w).toAdd, ⟨Additive.ofMul w, rfl⟩, h⟩

theorem project_eq_iff (x y : B) :
    P.project f (quotient f y) = P.project f (quotient f x) ↔
      ∃ w ∈ P.rational, ∃ a, w • (P.s + j.hom x) = P.s + j.hom y + j.hom (f.hom a) :=
  (P.project_eq f _ _).trans (P.transport_iff f x y).symm

/-- The parameter fibre in the common torus, after Weyl equivalence. -/
abbrev Fibre (a : cocycles B 1) := ↥(P.project f '' lifts f a)

theorem fibre_nonempty (a : cocycles B 1) :
    Nonempty (P.Fibre f a) ↔ (lifts f a).Nonempty := by
  unfold Fibre
  rw [Set.nonempty_coe_sort, Set.image_nonempty]

variable {P f} {a : cocycles B 1}

/-- Translation by the subgroup cut out by local triviality. -/
def translate (k : twists f) (x : P.Fibre f a) : P.Fibre f a :=
  ⟨P.project f k.val + x.val, by
    obtain ⟨u, hu, he⟩ := x.property
    refine ⟨k.val + u, (mem_lifts_iff_sub f hu _).mpr ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact k.property
    · rw [map_add, he]⟩

@[simp] theorem translate_zero (x : P.Fibre f a) : translate 0 x = x := by
  apply Subtype.ext
  change P.project f 0 + x.val = x.val
  rw [map_zero, zero_add]

theorem translate_add (k l : twists f) (x : P.Fibre f a) :
    translate (k + l) x = translate k (translate l x) := by
  apply Subtype.ext
  change P.project f (k.val + l.val) + x.val = P.project f k.val + (P.project f l.val + x.val)
  rw [map_add, add_assoc]

theorem transitive (x y : P.Fibre f a) : ∃ k : twists f, translate k x = y := by
  obtain ⟨u, hu, hx⟩ := x.property
  obtain ⟨v, hv, hy⟩ := y.property
  refine ⟨⟨v - u, (mem_lifts_iff_sub f hu v).mp hv⟩, Subtype.ext ?_⟩
  change P.project f (v - u) + x.val = y.val
  rw [map_sub, hx, hy, sub_add_cancel]

theorem translate_eq (x : P.Fibre f a) (k l : twists f) :
    translate k x = translate l x ↔ k - l ∈ P.shifts f := by
  rw [Subtype.ext_iff]
  change P.project f k.val + x.val = P.project f l.val + x.val ↔ _
  rw [add_left_inj, P.project_eq]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Additive.ofMul w, Subtype.ext hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.toMul, congrArg Subtype.val hw⟩

theorem stabilizer (x : P.Fibre f a) (k : twists f) :
    translate k x = x ↔ k ∈ P.shifts f := by
  simpa only [translate_zero, sub_zero] using translate_eq x k 0

/-- Splitting of the orbit map as a map of sets. -/
def fibreEquiv (x : P.Fibre f a) : twists f ≃ P.Fibre f a × P.shifts f :=
  let r (y : P.Fibre f a) := (transitive x y).choose
  have hr (y : P.Fibre f a) : translate (r y) x = y := (transitive x y).choose_spec
  { toFun k := ⟨translate k x, k - r (translate k x),
      (translate_eq x _ _).mp (hr (translate k x)).symm⟩
    invFun y := y.2.val + r y.1
    left_inv k := sub_add_cancel _ _
    right_inv := by
      rintro ⟨y, k⟩
      have hy : translate (k.val + r y) x = y := by
        rw [translate_add, hr, (stabilizer y _).mpr k.property]
      refine Prod.ext hy (Subtype.ext ?_)
      change k.val + r y - r (translate (k.val + r y) x) = k.val
      rw [hy, add_sub_cancel_right] }

theorem finite_fibre [Finite (twists f)] (x : P.Fibre f a) : Finite (P.Fibre f a) :=
  Finite.of_surjective (fun k => translate k x) (transitive x)

/-- The stabilizer-weighted orbit sum is the sum over all twists. -/
theorem sum_translates [Finite (twists f)] (x : P.Fibre f a) (v : P.Fibre f a → ℂ) :
    (∑ᶠ y, (Nat.card (P.shifts f) : ℂ) * v y) = ∑ᶠ k, v (translate k x) := by
  let := Fintype.ofFinite (twists f)
  let : Finite (P.Fibre f a) := finite_fibre x
  let := Fintype.ofFinite (P.Fibre f a)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_equiv (fibreEquiv x) (fun k => v (translate k x)) (fun z => v z.1)
      (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Lemma 4.1(i) in character form suffices to evaluate the inner sum of (6.5).
Here `χ` represents the inverse obstruction character. -/
theorem sum_character [Finite (twists f)] (x : P.Fibre f a) (v : P.Fibre f a → ℂ)
    (χ : AddChar (twists f) ℂ) (h : ∀ k, v (translate k x) = v x * χ k) :
    (∑ᶠ y, (Nat.card (P.shifts f) : ℂ) * v y) =
      if χ = 0 then v x * Nat.card (twists f) else 0 := by
  let := Fintype.ofFinite (twists f)
  rw [sum_translates x v, finsum_eq_sum_of_fintype]
  simp_rw [h]
  rw [← Finset.mul_sum, AddChar.sum_eq_ite, mul_ite, mul_zero, Nat.card_eq_fintype_card]

variable (P f)

/-- The replacement of the two reciprocal orders at (6.4). -/
theorem weight [Finite W] :
    (Nat.card (P.pairOuter f) : ℂ)⁻¹ * (Nat.card P.components : ℂ)⁻¹ =
      Nat.card (P.shifts f) * (Nat.card P.descendantOuter : ℂ)⁻¹ := by
  have h : (Nat.card P.descendantOuter : ℂ) =
      Nat.card (P.shifts f) * (Nat.card (P.pairOuter f) : ℂ) * Nat.card P.components := by
    exact_mod_cast (show Nat.card P.descendantOuter =
      Nat.card (P.shifts f) * Nat.card (P.pairOuter f) * Nat.card P.components from P.order f)
  have : Finite (P.shifts f) := Finite.of_surjective _ (P.shift f).toAdditive.rangeRestrict_surjective
  have hn : (Nat.card (P.shifts f) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [h, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The weighted fibre sum in the Weyl model, including the obstructed case. -/
theorem weighted_sum [Finite W] [Finite (twists f)] (x : P.Fibre f a) (v : P.Fibre f a → ℂ)
    (χ : AddChar (twists f) ℂ) (h : ∀ k, v (translate k x) = v x * χ k) :
    (∑ᶠ y, (Nat.card (P.pairOuter f) : ℂ)⁻¹ * (Nat.card P.components : ℂ)⁻¹ * v y) =
      if χ = 0 then (Nat.card P.descendantOuter : ℂ)⁻¹ * (v x * Nat.card (twists f)) else 0 := by
  simp_rw [P.weight f, mul_comm (Nat.card (P.shifts f) : ℂ) (Nat.card P.descendantOuter : ℂ)⁻¹,
    mul_assoc]
  rw [← mul_finsum, sum_character x v χ h, mul_ite, mul_zero]

end Langlands.Stabilization.Geometric.Descent.Parameter.WeylData
