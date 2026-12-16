import Langlands.Endoscopy.Real.RealEllipticWeylStatement

/-! # The twisted determinant on the negative root spaces of the elliptic chart -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticDenominator

variable {m : ℕ}

/-- Put the two isotropic axes of each pair in the two summands of `Index`. -/
def axes (m : ℕ) : Pairs m ≃ₗ[ℂ] Space m ℂ where
  toFun x := Sum.elim (fun i => (x i).1) (fun i => (x i).2)
  invFun x i := (x (.inl i), x (.inr i))
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' c x := by funext i; cases i <;> rfl

theorem cross_axes (x y : Pairs m) :
    cross x y = ∑ i : Index m, axes m x i * axes m y i.swap := by
  rw [Fintype.sum_sum_type, cross, Finset.sum_add_distrib]
  rfl

/-- The twisted element acting on the split coordinates. -/
def action (a : Points m) : Space m ℂ ≃ₗ[ℂ] Space m ℂ :=
  (axes m).symm.trans ((lastSwap m).trans ((scale a).trans (axes m)))

theorem action_chart {d : ℝˣ} {s : PairSigns m} {e : Chart d s} (E : ComplexChart e)
    (a : Points m) (x : Space m ℂ) :
    axes m (E.coord ((E.twisted a).val x)) = action a (axes m (E.coord x)) := by
  change axes m (E.coord ((E.rotate a).val (E.mirror.val x))) =
    axes m (scale a (lastSwap m ((axes m).symm (axes m (E.coord x)))))
  rw [E.rotate_apply, E.mirror_apply, LinearEquiv.symm_apply_apply]

abbrev Operators (m : ℕ) := Module.End ℂ (Space m ℂ)

def entry (X : Operators m) (i j : Index m) := X (Pi.single j 1) i

/-- Strictly lower triangular endomorphisms skew for the split symmetric form. -/
def lower (m : ℕ) : Submodule ℂ (Operators m) where
  carrier := {X | (∀ i j, position m i ≤ position m j → entry X i j = 0) ∧
    ∀ i j, entry X i j = -entry X j.swap i.swap}
  zero_mem' := by simp [entry]
  add_mem' := by
    intro X Y hX hY
    constructor
    · intro i j hij
      change entry X i j + entry Y i j = 0
      rw [hX.1 i j hij, hY.1 i j hij, add_zero]
    · intro i j
      change entry X i j + entry Y i j = -(entry X _ _ + entry Y _ _)
      rw [hX.2 i j, hY.2 i j, neg_add]
  smul_mem' := by
    intro c X hX
    constructor
    · intro i j hij
      change c * entry X i j = 0
      rw [hX.1 i j hij, mul_zero]
    · intro i j
      change c * entry X i j = -(c * entry X j.swap i.swap)
      rw [hX.2 i j, mul_neg]

def adjoint (a : Points m) : Module.End ℂ (Operators m) where
  toFun X := (action a).toLinearMap.comp (X.comp (action a).symm.toLinearMap)
  map_add' X Y := by ext x; simp
  map_smul' c X := by ext x; simp

theorem adjoint_apply (a : Points m) (X : Operators m) (x : Space m ℂ) :
    adjoint a X (action a x) = action a (X x) := by
  change action a (X ((action a).symm (action a x))) = _
  rw [LinearEquiv.symm_apply_apply]

def difference (a : Points m) (h : ∀ X ∈ lower m, adjoint a X ∈ lower m) :
    Module.End ℂ (lower m) where
  toFun X := X - (adjoint a).restrict h X
  map_add' X Y := by rw [map_add]; exact add_sub_add_comm X Y _ _
  map_smul' c X := by rw [map_smul]; exact (smul_sub c X _).symm

/-- The two roots on each pair of ordinary indices, then the two-element orbits
involving the last plane. -/
def product (a : Points m) : ℂ :=
  (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2},
    (1 - (a (some p.val.2) / a (some p.val.1)).val) *
    (1 - ((a (some p.val.1) * a (some p.val.2))⁻¹).val)) *
    ∏ i : Fin m, (1 - ((a (some i))⁻¹).val ^ 2)

theorem product_congr {a b : Points m} (h : ∀ i, a (some i) = b (some i)) :
    product a = product b := by simp only [product, h]

theorem product_ne_zero {a : Points m} (ha : Function.Injective (eigenvalues a)) :
    product a ≠ 0 := by
  unfold product
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨⟨i, j⟩, hij⟩ _
    change (1 - (a (some j) / a (some i)).val) * (1 - ((a (some i) * a (some j))⁻¹).val) ≠ 0
    apply mul_ne_zero
    · intro h
      have he : a (some j) / a (some i) = 1 := Units.ext (sub_eq_zero.mp h).symm
      have hij' := ha (show eigenvalues a (.inl (some j)) = eigenvalues a (.inl (some i)) from
        congrArg Units.val (div_eq_one.mp he))
      exact (ne_of_lt hij) (Option.some.inj (Sum.inl.inj hij')).symm
    · intro h
      have he : (a (some i) * a (some j))⁻¹ = 1 := Units.ext (sub_eq_zero.mp h).symm
      have he' : a (some i) = (a (some j))⁻¹ := eq_inv_of_mul_eq_one_left (inv_eq_one.mp he)
      have hij' := ha (show eigenvalues a (.inl (some i)) = eigenvalues a (.inr (some j)) from
        congrArg Units.val he')
      cases hij'
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _ h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with he | he
    · exact absurd (ha (show eigenvalues a (.inr (some i)) = eigenvalues a (.inl none) from he))
        (by simp)
    · exact absurd (ha (show eigenvalues a (.inr (some i)) = eigenvalues a (.inr none) from he))
        (by simp)

theorem product_ne_zero_iff (a : Points m) :
    product a ≠ 0 ↔ Function.Injective (eigenvalues a) := by
  refine ⟨fun h => ?_, product_ne_zero⟩
  unfold product at h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  have hp (i j : Fin m) (hij : i < j) :
      a (some i) ≠ a (some j) ∧ a (some i) * a (some j) ≠ 1 := by
    have he := Finset.prod_ne_zero_iff.mp h₁ ⟨(i,j), hij⟩ (Finset.mem_univ _)
    change (1 - (a (some j) / a (some i)).val) * (1 - ((a (some i) * a (some j))⁻¹).val) ≠ 0 at he
    constructor
    · intro heq
      apply (mul_ne_zero_iff.mp he).1
      rw [heq, div_self', Units.val_one, sub_self]
    · intro heq
      apply (mul_ne_zero_iff.mp he).2
      rw [heq, inv_one, Units.val_one, sub_self]
  have hi : Function.Injective (fun i => a (some i)) := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd he (hp i j hij).1
    · exact hij
    · exact absurd he.symm (hp j i hij).1
  have hs (i : Fin m) : a (some i) ^ 2 ≠ 1 := by
    intro he
    apply Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ _)
    rw [← Units.val_pow_eq_pow_val, inv_pow, he, inv_one, Units.val_one, sub_self]
  have hmix (i j : Fin m) : a (some i) ≠ (a (some j))⁻¹ := by
    intro he
    have hmul : a (some i) * a (some j) = 1 := by rw [he, inv_mul_cancel]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (hp i j hij).2 hmul
    · exact hs i ((sq _).trans hmul)
    · exact (hp j i hij).2 ((mul_comm _ _).trans hmul)
  have hsign (i : Fin m) : (a (some i)).val ≠ 1 ∧ (a (some i)).val ≠ -1 := by
    constructor <;> intro he <;> apply hs i <;> apply Units.ext <;>
      simp only [Units.val_pow_eq_pow_val, he, Units.val_one] <;> norm_num
  have hinv (i : Fin m) : ((a (some i))⁻¹).val ≠ 1 ∧ ((a (some i))⁻¹).val ≠ -1 := by
    have he := Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ _)
    constructor <;> intro hx <;> apply he <;> rw [hx] <;> norm_num
  intro i j hij
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp only [eigenvalues] at hij
  · rfl
  · exact absurd hij.symm (hsign j).1
  · norm_num at hij
  · exact absurd hij.symm (hinv j).1
  · exact absurd hij (hsign i).1
  · exact congrArg (fun k => Sum.inl (some k)) (hi (Units.ext hij))
  · exact absurd hij (hsign i).2
  · exact absurd (Units.ext hij) (hmix i j)
  · norm_num at hij
  · exact absurd hij.symm (hsign j).2
  · rfl
  · exact absurd hij.symm (hinv j).2
  · exact absurd hij (hinv i).1
  · exact absurd (Units.ext hij.symm) (hmix j i)
  · exact absurd hij (hinv i).2
  · exact congrArg (fun k => Sum.inr (some k)) (hi (inv_injective (Units.ext hij)))

end EllipticDenominator

open EllipticDenominator

/-- The negative root spaces are stable and the determinant on them is the orbit product. -/
def RealEllipticDenominatorStatement : Prop :=
  ∀ (m : ℕ) (a : Points m), ∃ h : ∀ X ∈ lower m, adjoint a X ∈ lower m,
    LinearMap.det (M := ↥(lower m)) (difference a h) = product a

theorem RealEllipticDenominatorStatement.regular (h : RealEllipticDenominatorStatement)
    (hr : RealEllipticRegularStatement) {m : ℕ} {d : ℝˣ} {s : PairSigns m}
    {e : Chart d s} (E : ComplexChart e) (a : Points m) :
    ∃ stable : ∀ X ∈ lower m, adjoint a X ∈ lower m,
      LinearMap.det (M := ↥(lower m)) (difference a stable) ≠ 0 ↔ E.AbelianFixed a := by
  obtain ⟨stable, hdet⟩ := h m a
  exact ⟨stable, by rw [hdet, product_ne_zero_iff, hr.abelian_iff]⟩

open EllipticPairing
open EllipticWeil (normalClass)

namespace EllipticDenominator

variable {m : ℕ}

/-- A term expressed in signed coordinates, before the common sign of the sum. -/
def term (s t r : PairSigns m) (b : Half m → ℕ) (u : CompactElliptic m) (w : SignedOrder m) : ℂ :=
  ((signLabel m (w.pullSigns t / s) r * ellipticCharacter b (w.pullCircle u))⁻¹).val /
    product (includeCircle m (w.pullCircle u))

theorem product_representative (z : PairSigns m) (v : CompactElliptic m) (a : Points m) :
    product (representative m (z,v) / boundary m a).val.2 = product (includeCircle m v) := by
  apply product_congr
  intro i
  change includeCircle m v (some i) / (a (some i) / a (some i)) = _
  rw [div_self', div_one]

theorem product_pull_ne_zero (u : CompactElliptic m)
    (hu : Function.Injective (eigenvalues (includeCircle m u))) (w : SignedOrder m) :
    product (includeCircle m (w.pullCircle u)) ≠ 0 := by
  rw [← w.pull_includeCircle]
  apply product_ne_zero
  let v : SignedOrder m := (w.1.symm, fun i => w.2 (w.1.symm i))
  have hv : v.Matches (includeCircle m u) (w.pull (includeCircle m u)) := by
    intro i
    change includeCircle m u (some i) =
      SignedOrder.oriented (SignedOrder.oriented
        (includeCircle m u (some (w.1 (w.1.symm i)))) (w.2 (w.1.symm i))) (w.2 (w.1.symm i))
    rw [Equiv.apply_symm_apply]
    cases w.2 (w.1.symm i) <;> simp [SignedOrder.oriented]
  exact hv.simple hu

end EllipticDenominator

theorem RealEllipticDenominatorStatement.term_eq (h : RealEllipticDenominatorStatement)
    {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
    (E : ComplexChart e) (F : ComplexChart f) (w : SignedOrder m)
    {n : full m (complexUnit d)} (hn : ∃ a, n = E.lift w * E.rotate a)
    {u : CompactElliptic m} (hu : Function.Injective (eigenvalues (includeCircle m u)))
    {p : cycles m} (hp : E.Represents F (E.transition F * n) u p)
    {P : Pairing m} (hP : Normalized P) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) :
    ∃ stable : ∀ X ∈ lower m, adjoint p.val.2 X ∈ lower m,
      LinearMap.det (M := ↥(lower m)) (difference p.val.2 stable) ≠ 0 ∧
      (P (normalClass m (frequency r b)⁻¹) (classOf m p)).val /
        LinearMap.det (M := ↥(lower m)) (difference p.val.2 stable) = term s t r b u w := by
  obtain ⟨stable, hdet⟩ := h m p.val.2
  refine ⟨stable, ?_⟩
  rw [hdet, E.pairing_lift F w hn hp hP r b hb]
  obtain ⟨a, rfl⟩ := hn
  rw [E.represents_unique F hp (E.represents_lift F w u a), product_representative]
  exact ⟨product_pull_ne_zero u hu w, rfl⟩

end Langlands.Endoscopy.Real
