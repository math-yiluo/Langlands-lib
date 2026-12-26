import Langlands.Stabilization.Local.WeilLocalization

/-! # Normalizing two-term cocycles with the same restriction -/

namespace Langlands.Stabilization.Local.EllipticFiniteness

open WeilLocalization

variable {Γ A B W : Type*} [Group Γ] [Fintype Γ] [CommGroup A] [CommGroup B]
  [TopologicalSpace A] [Group W] [TopologicalSpace W]
  {D : Terms Γ A B} {q : W →* Γ}

omit [Fintype Γ] in
private theorem ratio_constant {x y : Cocycle D q} (he : y.restrict = x.restrict)
    {u v : W} (huv : q u = q v) : y.f u / x.f u = y.f v / x.f v := by
  let k := u * v⁻¹
  have hk : q k = 1 := by rw [map_mul, map_inv, huv, mul_inv_cancel]
  have hxy : y.f k = x.f k := DFunLike.congr_fun he ⟨k, hk⟩
  have hkv : k * v = u := inv_mul_cancel_right _ _
  rw [← hkv, y.law, x.law, hk, map_one, MulAut.one_apply, MulAut.one_apply, hxy,
    mul_div_mul_left_eq_div]

private theorem normalize {m : ℕ}
    (hnorm : ∀ b : B, ∃ c : A, (∀ g, D.first g c = c) ∧
      D.d c = (∏ g, D.second g b) ^ m)
    (hroot : ∀ a : A, ∃ t, t ^ (Fintype.card Γ * m) = a)
    (s : Γ → W) (hs : ∀ g, q (s g) = g)
    (x y : Cocycle D q) (he : y.restrict = x.restrict) :
    ∃ t : A, (∀ g, ((y.f (s g) / x.f (s g)) / (D.first g t / t)) ^
      (Fintype.card Γ * m) = 1) ∧
      ((y.b / x.b) / D.d t) ^ (Fintype.card Γ * m) = 1 := by
  let r (g : Γ) := y.f (s g) / x.f (s g)
  let b := y.b / x.b
  have law (g k : Γ) : r (g * k) = r g * D.first g (r k) := by
    have hh : q (s (g * k)) = q (s g * s k) := by rw [map_mul, hs, hs, hs]
    unfold r
    rw [ratio_constant he hh, y.law, x.law, hs, map_div, div_mul_div_comm]
  have comp (g : Γ) : D.second g b = b * D.d (r g) := by
    unfold b r
    rw [map_div, ← hs g, y.compat, x.compat, hs, map_div, div_mul_div_comm]
  let P := ∏ g, r g
  have hP (g : Γ) : P = r g ^ Fintype.card Γ * D.first g P := by
    calc
      P = ∏ k, r (g * k) := (Equiv.prod_comp (Equiv.mulLeft g) r).symm
      _ = _ := by simp only [law, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, P, map_prod]
  have hB : (∏ g, D.second g b) = b ^ Fintype.card Γ * D.d P := by
    simp only [comp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, P, map_prod]
  obtain ⟨c, hc, hdc⟩ := hnorm b
  obtain ⟨t, ht⟩ := hroot (c / P ^ m)
  refine ⟨t, fun g => ?_, ?_⟩
  · change (r g / (D.first g t / t)) ^ _ = 1
    rw [div_pow, div_pow (D.first g t) t, ← map_pow, ht, map_div, hc, map_pow, div_div_div_cancel_left,
      pow_mul, ← div_pow, div_eq_iff_eq_mul.mpr (hP g), div_self']
  · change (b / D.d t) ^ _ = 1
    rw [div_pow, ← map_pow, ht, map_div, map_pow, hdc, hB, mul_pow, mul_div_cancel_right,
      pow_mul, div_self']

private theorem ratio_eq {G : Type*} [CommGroup G] {x y u v z : G}
    (he : (x / z) / u = (y / z) / v) : x / y = u / v := by
  have h := div_eq_one.mpr he
  rw [div_div_div_comm, div_div_div_cancel_right, div_eq_one] at h
  exact h

/-- The norm condition bounds the exponent of the difference of two classes
with a common restriction. Taking roots then gives finite coordinates. -/
theorem finite_fibre (D : Terms Γ A B) (q : W →* Γ) (hq : Function.Surjective q)
    {m : ℕ} (hnorm : ∀ b : B, ∃ c : A, (∀ g, D.first g c = c) ∧
      D.d c = (∏ g, D.second g b) ^ m)
    (hroot : ∀ a : A, ∃ t, t ^ (Fintype.card Γ * m) = a)
    (ha : Finite {a : A // a ^ (Fintype.card Γ * m) = 1})
    (hb : Finite {b : B // b ^ (Fintype.card Γ * m) = 1})
    (z : H10 D q) : {y : H10 D q | character y = character z}.Finite := by
  classical
  choose s hs using hq
  let Z := {y : H10 D q // character y = character z}
  let x := Quotient.out z
  let y (i : Z) := Quotient.out i.val
  have he (i : Z) : (y i).restrict = x.restrict := by
    change character (Quotient.mk _ (y i)) = character (Quotient.mk _ x)
    rw [Quotient.out_eq, Quotient.out_eq]
    exact i.property
  choose t ht hbt using fun i : Z => normalize hnorm hroot s hs x (y i) (he i)
  let f (i : Z) (g : Γ) : {a : A // a ^ (Fintype.card Γ * m) = 1} :=
    ⟨_, ht i g⟩
  let k (i : Z) : {b : B // b ^ (Fintype.card Γ * m) = 1} := ⟨_, hbt i⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun i : Z => (f i, k i))
  intro i j hij
  obtain ⟨hf, hk⟩ := Prod.mk.inj hij
  apply Subtype.ext
  rw [← Quotient.out_eq i.val, ← Quotient.out_eq j.val]
  apply Quotient.sound
  change Equivalent (y i) (y j)
  refine ⟨t j / t i, ?_, fun w => ?_⟩
  · have h := ratio_eq (congrArg Subtype.val hk.symm)
    rw [map_div, mul_comm, ← h, div_mul_cancel]
  · have h := ratio_eq (congrArg Subtype.val (congrFun hf.symm (q w)))
    have hw := ratio_constant ((he j).trans (he i).symm) (hs (q w))
    change (y j).f (s (q w)) / (y i).f (s (q w)) =
      (D.first (q w) (t j) / t j) / (D.first (q w) (t i) / t i) at h
    rw [hw, div_div_div_comm, ← map_div] at h
    rw [div_eq_iff_eq_mul.mp h, div_eq_mul_inv]
    ac_rfl

end Langlands.Stabilization.Local.EllipticFiniteness
