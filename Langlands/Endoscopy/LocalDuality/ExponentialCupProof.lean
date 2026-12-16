import Langlands.Endoscopy.LocalDuality.ExponentialCup
import Mathlib.Algebra.Module.Projective

/-! # Logarithmic lifts and evaluation of the finite Tate pairing -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory Tate groupCohomology ClassFieldTheory.Local
open scoped MonoidalCategory TensorProduct

universe u

private lemma period_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma periodExp_eq_iff (z w : ℂ) :
    periodExp z = periodExp w ↔ ∃ n : ℤ, (n : ℂ) = z - w := by
  rw [periodExp, periodExp, Complex.exp_eq_exp_iff_exp_sub_eq_one,
    ← mul_sub, Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_comm (n : ℂ), mul_right_inj' period_ne_zero, eq_comm]

/-- Additive maps respect the scalars in the lifted copy of the integers. -/
private def liftedLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module IntegralScalar.{u} M] [Module IntegralScalar.{u} N] (f : M →+ N) :
    M →ₗ[IntegralScalar.{u}] N where
  toAddHom := f.toAddHom
  map_smul' r m := map_intCast_smul f IntegralScalar.{u} IntegralScalar.{u} r.down m

private def exponentialHom : ℂ →+ Additive ℂˣ where
  toFun z := Additive.ofMul (Units.mk0 (periodExp z) (Complex.exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    change periodExp 0 = 1
    simp [periodExp]
  map_add' z w := by
    apply Additive.toMul.injective
    apply Units.ext
    change periodExp (z + w) = periodExp z * periodExp w
    rw [periodExp, mul_add, Complex.exp_add]
    rfl

private lemma exponentialHom_surjective : Function.Surjective exponentialHom := by
  intro z
  refine ⟨Complex.log (z.toMul : ℂ) / (2 * Real.pi * Complex.I), ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change periodExp _ = (z.toMul : ℂ)
  rw [periodExp, mul_div_cancel₀ _ period_ne_zero, Complex.exp_log (Units.ne_zero _)]

variable {G : Type u} [Group G]

section Boundary

variable (D : Rep.{u} IntegralScalar.{u} G)

private lemma exists_logLift [Module.Free IntegralScalar.{u} D]
    (κ : fixedDual (integralAction D)) :
    ∃ L : D →+ ℂ, ∀ x : D, periodExp (L x) = (κ.val (Multiplicative.ofAdd x) : ℂ) := by
  obtain ⟨L, hL⟩ := Module.projective_lifting_property
    (liftedLinear.{u} exponentialHom) (liftedLinear (MonoidHom.toAdditiveRight κ.val))
    exponentialHom_surjective
  refine ⟨L.toAddMonoidHom, fun x => ?_⟩
  exact congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) (LinearMap.congr_fun hL x)

private lemma exists_boundary [Module.Free IntegralScalar.{u} D]
    (κ : fixedDual (integralAction D)) : ∃ b, IsExponentialBoundary D κ b := by
  obtain ⟨L, hL⟩ := exists_logLift D κ
  have h : ∀ (g : G) (x : D), ∃ n : ℤ, (n : ℂ) = L (D.ρ g⁻¹ x) - L x := by
    intro g x
    apply (periodExp_eq_iff _ _).mp
    rw [hL, hL, show κ.val (Multiplicative.ofAdd (D.ρ g⁻¹ x)) = _ from κ.property g⁻¹ x]
  choose n hn using h
  let f (g : G) : D →+ IntegralScalar.{u} := AddMonoidHom.mk' (fun x => ULift.up (n g x)) (by
    intro x y
    apply ULift.ext
    change n g (x + y) = n g x + n g y
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, hn, hn, hn, map_add, map_add, map_add]
    abel)
  refine ⟨fun g => liftedLinear (f g), ?_, L, hL, hn⟩
  intro g h x
  apply ULift.ext
  change n (g * h) x = n g x + n h (D.ρ g⁻¹ x)
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, hn, hn, hn, mul_inv_rev, map_mul, Module.End.mul_apply]
  abel

end Boundary

section Coboundaries

variable {R : Type u} [CommRing R] (A D : Rep.{u} R G) (b : G → D →ₗ[R] R)

/-- Contract the dual cocycle identity after acting on the tensor. -/
private lemma contract_mul (hb : IsDualCocycle D b) (g h : G) (t : A ⊗[R] D) :
    contractRight A D (b (g * h)) ((A ⊗ D).ρ g t) =
      contractRight A D (b g) ((A ⊗ D).ρ g t) + A.ρ g (contractRight A D (b h) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    change b (g * h) (D.ρ g x) • A.ρ g a =
      b g (D.ρ g x) • A.ρ g a + A.ρ g (b h x • a)
    rw [hb, D.ρ.inv_self_apply, add_smul, map_smul]
  | add s t hs ht =>
    simp only [map_add, hs, ht]
    abel

/-- The cup with a principal one-cocycle is the differential of the negative
contraction. Thus evaluation gives the same class on any representative. -/
private lemma change_representative (hb : IsDualCocycle D b)
    (z z₀ : cocycles₁ (A ⊗ D)) (hz : H1π _ z = H1π _ z₀)
    (c₀ : cocycles₂ A) (hc₀ : c₀.val = evaluationCup A D b z₀.val) :
    ∃ c : cocycles₂ A, c.val = evaluationCup A D b z.val ∧ H2π A c = H2π A c₀ := by
  obtain ⟨w, hw⟩ := (H1π_eq_iff z z₀).mp hz
  let k : G → A := fun g => -contractRight A D (b g) ((A ⊗ D).ρ g w)
  have hd : d₁₂ A k = evaluationCup A D b z.val - evaluationCup A D b z₀.val := by
    funext ⟨g, h⟩
    have hw' : (A ⊗ D).ρ h w - w = z.val h - z₀.val h := congrFun hw h
    change A.ρ g (k h) - k (g * h) + k g =
      contractRight A D (b g) ((A ⊗ D).ρ g (z.val h)) -
      contractRight A D (b g) ((A ⊗ D).ρ g (z₀.val h))
    rw [← map_sub, ← map_sub, ← hw', map_sub, map_sub]
    dsimp only [k]
    rw [map_neg, map_mul, Module.End.mul_apply, contract_mul A D b hb]
    abel
  let c : cocycles₂ A := ⟨d₁₂ A k + c₀.val,
    (cocycles₂ A).add_mem (d₁₂_apply_mem_cocycles₂ k) c₀.property⟩
  refine ⟨c, ?_, (H2π_eq_iff _ _).mpr ⟨k, ?_⟩⟩
  · change d₁₂ A k + c₀.val = _
    rw [hd, hc₀, sub_add_cancel]
  · change d₁₂ A k = d₁₂ A k + c₀.val - c₀.val
    rw [add_sub_cancel_right]

end Coboundaries

private lemma periodExp_of_rationalClass {q r : ℚ} (h : rationalClass q = rationalClass r) :
    periodExp (q : ℂ) = periodExp (r : ℂ) := by
  have hz : rationalClass (q - r) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp hz
  apply (periodExp_eq_iff _ _).mpr
  refine ⟨k, ?_⟩
  exact_mod_cast hk

variable [Fintype G] (A D : Rep.{u} IntegralScalar.{u} G)

/-- The inverse action is a reindexing of the norm. The minus sign in `dualSum`
therefore leaves the positive multiple of the logarithm. -/
private lemma dualSum_eq (b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (L : D →+ ℂ)
    (hb : ∀ (g : G) (x : D), ((b g x).down : ℂ) = L (D.ρ g⁻¹ x) - L x)
    (x : D) (hx : (∑ g : G, D.ρ g x) = 0) :
    ((dualSum D b x).down : ℂ) = (Fintype.card G : ℂ) * L x := by
  have hnx : (∑ g : G, D.ρ g⁻¹ x) = 0 :=
    (Equiv.sum_comp (Equiv.inv G) (fun g => D.ρ g x)).trans hx
  change (integralScalarEquiv (-∑ g : G, b g x) : ℂ) = _
  rw [map_neg, map_sum, Int.cast_neg, Int.cast_sum]
  change -(∑ g : G, ((b g x).down : ℂ)) = _
  simp_rw [hb]
  rw [Finset.sum_sub_distrib, ← map_sum, hnx, map_zero, zero_sub, neg_neg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma normalized_phase (inv : H2 A →+ RationalModIntegers) (a : cocycles₂ A)
    (ha : inv (H2π A a) = rationalClass (1 / (Fintype.card G : ℚ)))
    (n : ℤ) (w : ℂ) (hn : (n : ℂ) = (Fintype.card G : ℂ) * w)
    (q : ℚ) (hq : rationalClass q = inv (n • H2π A a)) : periodExp (q : ℂ) = periodExp w := by
  have he : rationalClass q = rationalClass (n • (1 / (Fintype.card G : ℚ))) := by
    rw [hq, map_zsmul, map_zsmul, ha]
  rw [periodExp_of_rationalClass he, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast, hn]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm _ w, mul_assoc, mul_one_div, div_self hG, mul_one]

/-- The exponential boundary exists, and the positively normalized evaluation
cup recovers the fixed character on torsion coinvariants. -/
theorem exponentialCup : ExponentialCupStatement.{u} := by
  intro hnorm G _ _ A D _ _ κ
  refine ⟨exists_boundary D κ, ?_⟩
  intro inv a ha e he b hb ξ z hz
  obtain ⟨hcoc, L, hL, hdiff⟩ := hb
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨hnx, z₀, hz₀, he₀⟩ := he ξ x hx
  obtain ⟨c₀, hc₀, hclass⟩ := (hnorm A D a x hnx).2 b hcoc
  rw [← hz₀] at hc₀
  obtain ⟨c, hc, hcc⟩ := change_representative A D b hcoc z z₀ (hz.trans he₀.symm) c₀ hc₀
  refine ⟨c, hc, ?_⟩
  intro q hq
  have hs : H2π A c₀ = (dualSum D b x).down • H2π A a :=
    hclass.trans (Int.cast_smul_eq_zsmul IntegralScalar.{u} (dualSum D b x).down (H2π A a))
  rw [hcc, hs] at hq
  rw [normalized_phase A inv a ha _ _ (dualSum_eq D b L hdiff x hnx) q hq, hL]
  change _ = (onCoinvariants (integralAction D) κ (Multiplicative.ofAdd ξ.val) : ℂ)
  rw [← hx]
  rfl

end Langlands.Endoscopy.LocalDuality
