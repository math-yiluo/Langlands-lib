import Langlands.CommutativeAlgebra.AdicAlgHomLifting
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Tactic.Ring

/-! # Adic lifting by normalization of an integral diagonal -/

open scoped TensorProduct
open Algebra.TensorProduct

namespace Langlands.CommutativeAlgebra
namespace AdicLifting

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
  [Algebra R A] [Algebra R C]

/-- Perturbing a generator of `I ^ d` by a term in `I ^ (d + 1)`
changes it by a unit factor. -/
private theorem generator {s p : C} {d : ℕ} (hs : IsLeftRegular s)
    [IsAdicComplete (Ideal.span {s}) C]
    (hp : p - s ^ d ∈ Ideal.span {s} ^ (d + 1)) :
    IsLeftRegular p ∧ Ideal.span {p} = Ideal.span {s} ^ d := by
  rw [pow_succ, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at hp
  obtain ⟨u, hu, h⟩ := hp
  have hunit : IsUnit (u + 1) :=
    Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (by
      rw [add_sub_cancel_right]
      exact IsAdicComplete.le_jacobson_bot _ hu)
  have he : p = s ^ d * (u + 1) := by rw [mul_add, h, mul_one, sub_add_cancel]
  rw [he, Ideal.span_singleton_mul_right_unit hunit, Ideal.span_singleton_pow]
  exact ⟨(hs.pow d).mul hunit.isRegular.1, rfl⟩

/-- Evaluate two linear maps on opposite factors and multiply in the target. -/
private noncomputable def pair (F G : A →ₗ[R] C) : A ⊗[R] A →ₗ[R] C :=
  (LinearMap.mul' R C).comp (TensorProduct.map F G)

private theorem pair_tmul (F G : A →ₗ[R] C) (a b : A) :
    pair F G (a ⊗ₜ[R] b) = F a * G b := rfl

/-- A tensor evaluating to `t ^ d` under multiplication has the expected image
modulo `J` as soon as `F` and `G` reduce to the same algebra map there. -/
private theorem pair_mod (F G : A →ₗ[R] C) {J : Ideal C}
    (hone : F 1 - 1 ∈ J) (hm : ∀ a b, F a * G b - F (a * b) ∈ J)
    {t : R} {d : ℕ} {e : A ⊗[R] A} (hμ : lmul' R e = algebraMap R A (t ^ d)) :
    pair F G e - algebraMap R C t ^ d ∈ J := by
  have aux (z : A ⊗[R] A) : pair F G z - F (lmul' R z) ∈ J := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [pair_tmul, lmul'_apply_tmul]; exact hm a b
    | add z w hz hw =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact J.add_mem hz hw
  have h := aux e
  rw [hμ, Algebra.algebraMap_eq_smul_one, map_smul, Algebra.smul_def, map_pow] at h
  have h' := J.mul_mem_left (algebraMap R C t ^ d) hone
  rw [mul_sub, mul_one] at h'
  simpa only [sub_add_sub_cancel] using J.add_mem h h'

/-- Moving one variable into the left factor costs one multiplicative defect. -/
private theorem first_error (F : A →ₗ[R] C) {J : Ideal C}
    (hm : ∀ a b, F a * F b - F (a * b) ∈ J) (x : A) (z : A ⊗[R] A) :
    pair F F ((x ⊗ₜ[R] (1 : A)) * z) - pair F F z * F x ∈ J := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [tmul_mul_tmul, one_mul, pair_tmul, pair_tmul, show
      F (x * a) * F b - F a * F b * F x = F b * -(F x * F a - F (x * a)) by ring]
    exact J.mul_mem_left _ (J.neg_mem (hm x a))
  | add z w hz hw =>
    rw [mul_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact J.add_mem hz hw

/-- On a pure tensor the mixed error is a product of two defects. -/
private theorem mixed_error (F : A →ₗ[R] C) {J : Ideal C}
    (hm : ∀ a b, F a * F b - F (a * b) ∈ J) (x y : A) (z : A ⊗[R] A) :
    pair F F ((x ⊗ₜ[R] y) * z) - pair F F (((1 : A) ⊗ₜ[R] y) * z) * F x -
      (pair F F ((x ⊗ₜ[R] (1 : A)) * z) - pair F F z * F x) * F y ∈ J * J := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [tmul_mul_tmul, one_mul, pair_tmul]
    convert Ideal.mul_mem_mul (hm x a) (hm y b) using 1
    ring
  | add z w hz hw =>
    simp only [mul_add, map_add, add_mul, add_sub_add_comm]
    exact (J * J).add_mem hz hw

/-- Normalizing the tensor average by its value at one produces a unital linear map
with a quadratic bound on the multiplicative error. -/
private theorem normalize (F : A →ₗ[R] C) {J K : Ideal C}
    (hm : ∀ a b, F a * F b - F (a * b) ∈ J) {e : A ⊗[R] A}
    (he : ∀ x : A, ((1 : A) ⊗ₜ[R] x - x ⊗ₜ[R] (1 : A)) * e = 0)
    (hp : IsLeftRegular (pair F F e)) (hJ : J = Ideal.span {pair F F e} * K) :
    ∃ G : A →ₗ[R] C, G 1 = 1 ∧ (∀ x, G x - F x ∈ K) ∧
      ∀ x y, G x * G y - G (x * y) ∈ K * K := by
  let p := pair F F e
  have aux (x : A) : ∃ v : C, v - F x ∈ K ∧
      p * v = pair F F ((x ⊗ₜ[R] (1 : A)) * e) := by
    have h := first_error F hm x e
    rw [hJ, Ideal.mem_span_singleton_mul] at h
    obtain ⟨w, hw, hw'⟩ := h
    refine ⟨w + F x, by rwa [add_sub_cancel_right], ?_⟩
    rw [mul_add, hw', sub_add_cancel]
  choose g hg hval using aux
  let G : A →ₗ[R] C :=
    { toFun := g
      map_add' := fun x y => hp (by
        change p * g (x + y) = p * (g x + g y)
        rw [mul_add, hval, hval, hval, TensorProduct.add_tmul, add_mul, map_add])
      map_smul' := fun r x => hp (by
        change p * g (r • x) = p * (r • g x)
        rw [mul_smul_comm, hval, hval, ← TensorProduct.smul_tmul', smul_mul_assoc, map_smul]) }
  refine ⟨G, hp ?_, hg, ?_⟩
  · change p * g 1 = p * 1
    rw [hval, ← one_def, one_mul, mul_one]
  intro x y
  have move (a : A) : ((1 : A) ⊗ₜ[R] a) * e = (a ⊗ₜ[R] (1 : A)) * e :=
    sub_eq_zero.mp (by rw [← sub_mul, he])
  have move₂ : (x ⊗ₜ[R] y) * e = ((x * y) ⊗ₜ[R] (1 : A)) * e := by
    calc
      _ = (x ⊗ₜ[R] (1 : A)) * (((1 : A) ⊗ₜ[R] y) * e) := by
        rw [← mul_assoc, tmul_mul_tmul, mul_one, one_mul]
      _ = _ := by rw [move, ← mul_assoc, tmul_mul_tmul, one_mul]
  have hmix := mixed_error F hm x y e
  rw [move₂, move, ← hval, ← hval, ← hval] at hmix
  have hle : J * J ≤ Ideal.span {p} * (K * K) := by
    have hJK : J ≤ K := hJ.le.trans Ideal.mul_le_right
    have hJJ : J * J ≤ J * K := Ideal.mul_le.mpr fun _ ha _ hb => Ideal.mul_mem_mul ha (hJK hb)
    exact hJJ.trans_eq (by rw [hJ, mul_assoc])
  have hprod : p * ((g x - F x) * (g y - F y)) ∈ Ideal.span {p} * (K * K) :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self p) (Ideal.mul_mem_mul (hg x) (hg y))
  have err : p * (g x * g y - g (x * y)) ∈ Ideal.span {p} * (K * K) := by
    convert (Ideal.span {p} * (K * K)).sub_mem hprod (hle hmix) using 1
    dsimp [p]
    ring
  obtain ⟨w, hw, hw'⟩ := Ideal.mem_span_singleton_mul.mp err
  change g x * g y - g (x * y) ∈ K * K
  rwa [← hp hw']

open Ideal.Quotient

/-- Raise the working precision by one while retaining the reduction at `n`. -/
private theorem improve [Module.Projective R A] {t : R} {d n : ℕ}
    (hd : HasIntegralDiagonal R A t d) (hn : d < n) (ht : IsLeftRegular (algebraMap R C t))
    [IsAdicComplete (Ideal.span {algebraMap R C t}) C] :
    let I := Ideal.span {algebraMap R C t}
    ∀ f : A →ₐ[R] C ⧸ I ^ (n + d), ∃ g : A →ₐ[R] C ⧸ I ^ (n + 1 + d), ∀ x,
      factorPow I (show n ≤ n + 1 + d by omega) (g x) =
        factorPow I (Nat.le_add_right n d) (f x) := by
  intro I f
  obtain ⟨e, he, hμ⟩ := hd
  obtain ⟨F, hF⟩ := Module.projective_lifting_property (mkₐ R (I ^ (n + d))).toLinearMap
    f.toLinearMap (mkₐ_surjective R _)
  have hq (x : A) : mk (I ^ (n + d)) (F x) = f x := LinearMap.congr_fun hF x
  have hone : F 1 - 1 ∈ I ^ (n + d) := Ideal.Quotient.eq.mp (by rw [hq, map_one, map_one])
  have hm (x y : A) : F x * F y - F (x * y) ∈ I ^ (n + d) :=
    Ideal.Quotient.eq.mp (by rw [map_mul, hq, hq, hq, map_mul])
  obtain ⟨hp, hspan⟩ := generator ht
    (Ideal.pow_le_pow_right (show d + 1 ≤ n + d by omega) (pair_mod F F hone hm hμ))
  have hJ : I ^ (n + d) = Ideal.span {pair F F e} * I ^ n := by
    rw [hspan, pow_add, mul_comm]
  obtain ⟨G, hG, hdiff, hmul⟩ := normalize F hm he hp hJ
  let L := (mkₐ R (I ^ (n + 1 + d))).toLinearMap.comp G
  have hL : L 1 = 1 := by change mk _ (G 1) = 1; rw [hG, map_one]
  have hLm (x y : A) : L (x * y) = L x * L y := by
    change mk (I ^ (n + 1 + d)) (G (x * y)) = mk _ (G x) * mk _ (G y)
    rw [← map_mul, eq_comm, Ideal.Quotient.eq]
    apply Ideal.pow_le_pow_right (show n + 1 + d ≤ n + n by omega)
    rw [pow_add]
    exact hmul x y
  refine ⟨AlgHom.ofLinearMap L hL hLm, fun x => ?_⟩
  rw [← hq]
  exact Ideal.Quotient.eq.mpr (hdiff x)

/-- Successive improvements agree at the lower precisions `n + k`. Those reductions
form a compatible family, to which we apply adic completeness. -/
private theorem exists_lift [Module.Projective R A] {t : R} {d n : ℕ}
    (hd : HasIntegralDiagonal R A t d) (hn : d < n) (ht : IsLeftRegular (algebraMap R C t))
    [IsAdicComplete (Ideal.span {algebraMap R C t}) C] :
    let I := Ideal.span {algebraMap R C t}
    ∀ f : A →ₐ[R] C ⧸ I ^ (n + d), ∃ g : A →ₐ[R] C, ∀ x,
      mk (I ^ n) (g x) = factorPow I (Nat.le_add_right n d) (f x) := by
  intro I f
  choose step hstep using fun k : ℕ => improve hd (show d < n + k by omega) ht
  let approx : (k : ℕ) → A →ₐ[R] C ⧸ I ^ (n + k + d) :=
    Nat.rec (motive := fun k => A →ₐ[R] C ⧸ I ^ (n + k + d)) f step
  let q (k : ℕ) : A →ₐ[R] C ⧸ I ^ (n + k) :=
    (factorₐ R (Ideal.pow_le_pow_right (Nat.le_add_right (n + k) d))).comp (approx k)
  have ha : StrictMono (fun k : ℕ => n + k) := fun _ _ h => Nat.add_lt_add_left h _
  let u (k : ℕ) := (q k).toRingHom
  have hu : ∀ {k : ℕ}, (factorPow I (ha.monotone k.le_succ)).comp (u (k + 1)) = u k := by
    intro k
    apply RingHom.ext
    intro x
    change factorPow I (ha.monotone k.le_succ)
      (factorPow I (Nat.le_add_right (n + (k + 1)) d) (approx (k + 1) x)) =
        factorPow I (Nat.le_add_right (n + k) d) (approx k x)
    rw [factor_comp_apply]
    exact hstep k (approx k) x
  let g := IsAdicComplete.StrictMono.liftRingHom I ha u hu
  have hg (k : ℕ) (x : A) : mk (I ^ (n + k)) (g x) = q k x :=
    IsAdicComplete.StrictMono.mk_liftRingHom I ha u hu (n := k) x
  have hcomm : (fun r => g (algebraMap R A r)) = algebraMap R C := by
    apply IsHausdorff.StrictMono.funext' I ha
    intro k r
    rw [hg, AlgHom.commutes, mk_algebraMap]
  exact ⟨{ g with commutes' := congrFun hcomm }, fun x => hg 0 x⟩

/-- The mixed evaluation of the diagonal is regular and annihilates all differences. -/
private theorem unique {t : R} {d n : ℕ}
    (hd : HasIntegralDiagonal R A t d) (hn : d < n) (ht : IsLeftRegular (algebraMap R C t))
    [IsAdicComplete (Ideal.span {algebraMap R C t}) C] (g h : A →ₐ[R] C) :
    let I := Ideal.span {algebraMap R C t}
    (∀ x, mk (I ^ n) (g x) = mk (I ^ n) (h x)) → g = h := by
  intro I hagree
  obtain ⟨e, he, hμ⟩ := hd
  have hm (a b : A) : g a * h b - g (a * b) ∈ I ^ n :=
    Ideal.Quotient.eq.mp (by rw [map_mul, map_mul g, map_mul, hagree b])
  have hmod := pair_mod g.toLinearMap h.toLinearMap (J := I ^ n)
    (by simp) hm hμ
  have hpair : pair g.toLinearMap h.toLinearMap = (productMap g h).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [hpair] at hmod
  have hp : IsLeftRegular (productMap g h e) :=
    (generator ht (Ideal.pow_le_pow_right (show d + 1 ≤ n by omega) hmod)).1
  apply AlgHom.ext
  intro x
  have hx := congrArg (productMap g h) (he x)
  rw [map_mul, map_sub, productMap_right_apply, productMap_left_apply, map_zero,
    mul_comm, mul_sub, sub_eq_zero] at hx
  exact (hp hx).symm

end AdicLifting

/-- Every algebra map at precision `n + d` lifts uniquely with its prescribed
reduction at precision `n`, for `d < n`. -/
theorem adicAlgHomLifting : AdicAlgHomLiftingStatement := by
  intro R A C _ _ _ _ _ _ t d n hd hn ht I hc f
  obtain ⟨g, hg⟩ := AdicLifting.exists_lift hd hn ht f
  refine ⟨g, hg, fun h hh => AdicLifting.unique hd hn ht h g ?_⟩
  exact fun x => (hh x).trans (hg x).symm

end Langlands.CommutativeAlgebra
