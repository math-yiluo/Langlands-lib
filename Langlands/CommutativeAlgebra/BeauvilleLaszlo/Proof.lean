import Langlands.CommutativeAlgebra.BeauvilleLaszlo.VectorBundle
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.Abel

/-!
# Finite projective patching via compatible dual bases

The scalar square is cartesian, admits clearing of denominators, and has dense
image on the completion side. These facts suffice to construct a finite family
of compatible vectors and linear forms expressing the identity on both pieces.
The module of matching pairs then has this same dual basis over the base ring.
-/

noncomputable section
universe u
open CategoryTheory TensorProduct
namespace Langlands.CommutativeAlgebra.BeauvilleLaszlo
namespace Patching

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

section
variable (f : A)
local notation "j" => algebraMap A (Completion f)

private lemma approx (c : Completion f) (n : ℕ) : ∃ a : A, j f ^ n ∣ c - j a := by
  let I : Ideal A := Ideal.span {f}
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n c)
  have hm : c - j a ∈ I ^ n • (⊤ : Submodule A (Completion f)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton f), LinearMap.mem_ker,
      map_sub, sub_eq_zero]
    exact ha.symm
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hm
  obtain ⟨b, _, hb⟩ := hm
  change f ^ n • b = c - j a at hb
  exact ⟨a, b, by rw [Algebra.smul_def, map_pow] at hb; exact hb.symm⟩

private lemma reflect (a : A) (n : ℕ) (h : j f ^ n ∣ j a) : f ^ n ∣ a := by
  let I : Ideal A := Ideal.span {f}
  have H := map_dvd (AdicCompletion.evalₐ I n) h
  have hz : Ideal.Quotient.mk (I ^ n) (f ^ n) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← map_pow, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, hz, zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at H
  exact H

private lemma regular (hf : IsRegular f) : IsRegular (j f) := by
  apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
  suffices h : ∀ c : Completion f, j f * c = 0 → c = 0 by
    intro c d hcd
    change j f * c = j f * d at hcd
    exact sub_eq_zero.mp (h _ (by rw [mul_sub, hcd, sub_self]))
  intro c hc
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, b, hb⟩ := approx f c n
  have hd : f ^ (n+1) ∣ f * a := by
    apply reflect
    refine ⟨-b, ?_⟩
    rw [map_mul, pow_succ', mul_neg, mul_assoc, ← hb, mul_sub, hc, zero_sub, neg_neg]
  rw [pow_succ'] at hd
  have ha : f ^ n ∣ a := by
    obtain ⟨d, hd⟩ := hd
    exact ⟨d, hf.1 (hd.trans (mul_assoc _ _ _))⟩
  have hd' : j f ^ n ∣ c := by
    rw [← sub_add_cancel c (j a), hb]
    exact dvd_add (dvd_mul_right _ _) (by rw [← map_pow]; exact map_dvd j ha)
  obtain ⟨t, ht⟩ := hd'
  rw [ht, map_mul, ← map_pow, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
    Algebra.algebraMap_self_apply, map_zero]
  have hz : Ideal.Quotient.mk (Ideal.span {f} ^ n) (f ^ n) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hz, zero_mul]
end

variable [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
local notation "i₀" => algebraMap A B
local notation "j₀" => algebraMap A C
local notation "p₀" => algebraMap B D
local notation "q₀" => algebraMap C D

/-- Scalar properties used in the dual basis construction. -/
structure Square (f : A) (B C D : Type u) [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D] : Prop where
  comm : (algebraMap B D).comp (algebraMap A B) = (algebraMap C D).comp (algebraMap A C)
  inj : Function.Injective (algebraMap A B)
  inj' : Function.Injective (algebraMap C D)
  unit : IsUnit (algebraMap A B f)
  lift : ∀ b c, algebraMap B D b = algebraMap C D c → ∃ a, algebraMap A B a = b ∧ algebraMap A C a = c
  dense : ∀ c n, ∃ a, algebraMap A C f ^ (n : ℕ) ∣ c - algebraMap A C a
  clear : ∀ d, ∃ (n : ℕ) (c : C), algebraMap C D (algebraMap A C f) ^ n * d = algebraMap C D c

variable {f : A}
private theorem canonical [IsLocalization.Away f B] [IsLocalization.Away (j₀ f) D]
    (hf : IsRegular f) (hg : IsRegular (j₀ f))
    (h : (p₀).comp i₀ = (q₀).comp j₀)
    (hd : ∀ c n, ∃ a, j₀ f ^ (n : ℕ) ∣ c - j₀ a)
    (hr : ∀ a (n : ℕ), j₀ f ^ n ∣ j₀ a → f ^ n ∣ a) : Square f B C D := by
  have hq : Function.Injective q₀ := by
    intro x y he
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (j₀ f) he
    exact (hg.pow n).1 hn
  refine ⟨h, ?_, hq, IsLocalization.Away.algebraMap_isUnit f, ?_, hd, ?_⟩
  · intro x y he
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f he
    exact (hf.pow n).1 hn
  · intro b c he
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f b
    have hc : j₀ a = j₀ f ^ n * c := by
      apply hq
      have e : ∀ t, p₀ (i₀ t) = q₀ (j₀ t) := DFunLike.congr_fun h
      rw [← e, ← ha, map_mul, map_pow, he, e, mul_comm, map_mul, map_pow]
    obtain ⟨t, rfl⟩ := hr a n ⟨c, hc⟩
    rw [map_mul, map_pow] at ha hc
    exact ⟨t, (IsLocalization.Away.algebraMap_pow_isUnit f n).mul_right_inj.mp
      (ha.symm.trans (mul_comm _ _)), (hg.pow n).1 hc⟩
  · intro d
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (j₀ f) d
    exact ⟨n, c, (mul_comm _ _).trans hc⟩

variable (s : Square f B C D)
include s in
lemma Square.eq (a : A) : p₀ (i₀ a) = q₀ (j₀ a) := DFunLike.congr_fun s.comm a

include s in
lemma Square.unit' (n : ℕ) : IsUnit (q₀ (j₀ f) ^ n) := by
  rw [← s.eq]
  exact (s.unit.map p₀).pow n

section Bases
variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]

private theorem dualBasis (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (x : Fin n → M) (l : Fin n → M →ₗ[R] R), ∀ m : M, ∑ t, l t m • x t = m := by
  obtain ⟨n, u, v, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, fun t => u (Pi.basisFun R (Fin n) t), fun t => (LinearMap.proj t).comp v, fun m => ?_⟩
  simpa only [Pi.basisFun_repr, map_sum, map_smul, LinearMap.comp_apply, LinearMap.proj_apply,
    show u (v m) = m from DFunLike.congr_fun h m] using
    congrArg u ((Pi.basisFun R (Fin n)).sum_repr (v m))

/-- A linear form after scalar extension. -/
def form (S : Type u) [CommRing S] [Algebra R S] (l : M →ₗ[R] R) : S ⊗[R] M →ₗ[S] S :=
  ((Algebra.linearMap R S).comp l).liftBaseChange S

@[simp] lemma form_one (l : M →ₗ[R] R) (m : M) :
    form S l (1 ⊗ₜ[R] m) = algebraMap R S (l m) := by simp [form]

lemma one_tmul_smul (S : Type u) [CommRing S] [Algebra R S] (r : R) (m : M) :
    (1 : S) ⊗ₜ[R] (r • m) = algebraMap R S r • ((1 : S) ⊗ₜ[R] m) := by
  rw [← smul_tmul, Algebra.smul_def, smul_tmul', smul_eq_mul]

lemma from_one {N : Type u} [AddCommGroup N] [Module S N]
    {g h : S ⊗[R] M →ₗ[S] N} (H : ∀ m, g (1 ⊗ₜ[R] m) = h (1 ⊗ₜ[R] m)) : g = h := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a m =>
    rw [show a ⊗ₜ[R] m = a • ((1 : S) ⊗ₜ[R] m) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, H]

variable {ι : Type} [Fintype ι]
lemma expand {x : ι → M} {l : ι → M →ₗ[R] R} (h : ∀ m : M, ∑ t, l t m • x t = m)
    (z : S ⊗[R] M) : ∑ t, form S (l t) z • ((1 : S) ⊗ₜ[R] x t) = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
  | tmul a m =>
    rw [show a ⊗ₜ[R] m = a • ((1 : S) ⊗ₜ[R] m) by rw [smul_tmul', smul_eq_mul, mul_one]]
    simp_rw [map_smul, form_one, smul_eq_mul, mul_smul, ← one_tmul_smul, ← Finset.smul_sum,
      ← tmul_sum, h]

private lemma tensor_inj [Module.Finite R M] [Module.Projective R M]
    (hi : Function.Injective (algebraMap R S)) : Function.Injective fun m : M => (1 : S) ⊗ₜ[R] m := by
  obtain ⟨n, x, l, h⟩ := dualBasis R M
  intro a b he
  have eq : ∀ t, l t a = l t b := fun t => hi (by
    simpa only [form_one] using congrArg (form S (l t)) he)
  exact (h a).symm.trans (by simp_rw [eq, h])
end Bases

section
variable {ι : Type} [Fintype ι]
include s in
private lemma common (d : ι → D) : ∃ (n : ℕ) (c : ι → C),
    ∀ t, q₀ (j₀ f) ^ n * d t = q₀ (c t) := by
  classical
  choose k a ha using fun t => s.clear (d t)
  let n := Finset.univ.sup k
  refine ⟨n, fun t => j₀ f ^ (n - k t) * a t, fun t => ?_⟩
  have ht : k t ≤ n := Finset.le_sup (f := k) (Finset.mem_univ t)
  rw [map_mul, map_pow, ← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
end

variable {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module C Y]
    (e : D ⊗[B] X ≃ₗ[D] D ⊗[C] Y)
    {ι : Type} [Fintype ι]

/-- Agreement of vectors on the intersection. -/
def Match (x : X) (y : Y) : Prop := e (1 ⊗ₜ[B] x) = 1 ⊗ₜ[C] y

/-- Agreement of dual vectors on the intersection. -/
def Dual (l : X →ₗ[B] B) (m : Y →ₗ[C] C) : Prop :=
  ∀ z, form D l z = form D m (e z)

variable {e}
lemma Dual.eval {x : X} {y : Y} {l : X →ₗ[B] B} {m : Y →ₗ[C] C}
    (h : Dual e l m) (r : Match e x y) : p₀ (l x) = q₀ (m y) := by
  simpa only [show e (1 ⊗ₜ[B] x) = _ from r, form_one] using h (1 ⊗ₜ[B] x)

variable (e)

/- Clear the vector coordinates in a dual basis of Y, and the values of the
transported forms on its generators, with the same denominator. -/
include s in
private lemma clearBoth (x : ι → X) (l : ι → X →ₗ[B] B)
    [Module.Finite C Y] [Module.Projective C Y] :
    ∃ (k : ℕ) (y : ι → Y) (m : ι → Y →ₗ[C] C),
      (∀ t, Match e (i₀ f ^ k • x t) (y t)) ∧
      (∀ t, Dual e (i₀ f ^ k • l t) (m t)) := by
  classical
  obtain ⟨n, a, b, hab⟩ := dualBasis C Y
  let d := fun t r => form D (b r) (e (1 ⊗ₜ[B] x t))
  let d' := fun t r => form D (l t) (e.symm (1 ⊗ₜ[C] a r))
  obtain ⟨k, c, hc⟩ := common s (fun i : (ι × Fin n) ⊕ (ι × Fin n) =>
    Sum.elim (fun tr => d tr.1 tr.2) (fun tr => d' tr.1 tr.2) i)
  refine ⟨k, fun t => ∑ r, c (.inl (t,r)) • a r, fun t => ∑ r, c (.inr (t,r)) • b r, ?_, ?_⟩
  · intro t
    have H : ∀ r, q₀ (c (.inl (t,r))) = q₀ (j₀ f) ^ k * form D (b r) (e (1 ⊗ₜ[B] x t)) :=
      fun r => (hc (.inl (t,r))).symm
    simp only [Match, one_tmul_smul, map_pow, s.eq, map_smul, tmul_sum, H, mul_smul,
      ← Finset.smul_sum, expand hab]
  · intro t
    have H : ∀ r, q₀ (c (.inr (t,r))) = q₀ (j₀ f) ^ k * form D (l t) (e.symm (1 ⊗ₜ[C] a r)) :=
      fun r => (hc (.inr (t,r))).symm
    let g := ∑ r, c (.inr (t,r)) • b r
    have eq : form D g = q₀ (j₀ f) ^ k • (form D (l t)).comp e.symm.toLinearMap := by
      apply from_one
      intro y
      have hv := congrArg (fun z => form D (l t) (e.symm z))
        (expand (S := D) hab (1 ⊗ₜ[C] y))
      simp only [map_sum, map_smul, smul_eq_mul, form_one] at hv
      simp only [form_one, g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum,
        map_mul, H, mul_assoc, ← Finset.mul_sum, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hv]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
    have eq' : form D (i₀ f ^ k • l t) = q₀ (j₀ f) ^ k • form D (l t) := by
      apply from_one
      intro z
      simp only [form_one, LinearMap.smul_apply, smul_eq_mul, map_mul, map_pow, s.eq]
    intro z
    change form D _ z = form D g (e z)
    rw [eq, eq']
    simp

/-- A simultaneous expression for scalar multiplication as a sum of rank-one maps. -/
structure Frame (x : ι → X) (y : ι → Y) (l : ι → X →ₗ[B] B) (m : ι → Y →ₗ[C] C)
    (b : B) (c : C) : Prop where
  vec : ∀ t, Match e (x t) (y t)
  covec : ∀ t, Dual e (l t) (m t)
  left : ∀ z, ∑ t, l t z • x t = b • z
  right : ∀ z, ∑ t, m t z • y t = c • z

/- Scaling each vector and each form by the k-th power yields the (2k)-th
power times the identity. Check this on Y after embedding it in its localization. -/
include s in
private lemma scaledFrame [Module.Finite B X] [Module.Projective B X]
    [Module.Finite C Y] [Module.Projective C Y] :
    ∃ (k n : ℕ) (x : Fin n → X) (y : Fin n → Y) (l : Fin n → X →ₗ[B] B) (m : Fin n → Y →ₗ[C] C),
      Frame e x y l m (i₀ f ^ k) (j₀ f ^ k) := by
  obtain ⟨n, x, l, h⟩ := dualBasis B X
  obtain ⟨k, y, m, hy, hm⟩ := clearBoth s e x l
  refine ⟨k+k, n, fun t => i₀ f ^ k • x t, y, fun t => i₀ f ^ k • l t, m,
    hy, hm, fun z => ?_, fun z => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_comm (l _ _)
      (i₀ f ^ k), ← Finset.smul_sum, h, pow_add]
  · have hf' : ∀ t, form D (i₀ f ^ k • l t) = q₀ (j₀ f) ^ k • form D (l t) := by
      intro t
      apply from_one
      intro z
      simp only [form_one, LinearMap.smul_apply, smul_eq_mul, map_mul, map_pow, s.eq]
    apply tensor_inj s.inj'
    let w := e.symm (1 ⊗ₜ[C] z)
    have hw : e w = 1 ⊗ₜ[C] z := e.apply_symm_apply _
    have hv : ∀ t, q₀ (m t z) = q₀ (j₀ f) ^ k * form D (l t) w := by
      intro t
      rw [← form_one, ← hw, ← hm t, hf', LinearMap.smul_apply, smul_eq_mul]
    have ht : ∀ t, (1 : D) ⊗ₜ[C] y t = e (q₀ (j₀ f) ^ k • (1 ⊗ₜ[B] x t)) := by
      intro t
      rw [← show e _ = _ from hy t, one_tmul_smul, map_pow, s.eq]
    simp only [tmul_sum, one_tmul_smul, map_pow, pow_add, hv, ht, ← map_smul, mul_smul,
      smul_comm (form D _ w) (q₀ (j₀ f) ^ k), ← Finset.smul_sum, ← map_sum, expand h]
    rw [map_smul, map_smul, hw]

section Approximation
variable {e} {k : ℕ} {x : ι → X} {y : ι → Y} {l : ι → X →ₗ[B] B} {m : ι → Y →ₗ[C] C}
    (h : Frame e x y l m (algebraMap A B f ^ k) (algebraMap A C f ^ k))

/- Approximating the coefficients modulo the (2k)-th power leaves precision k
when we divide the combination by the k-th power on the open piece. -/
include s in
private lemma coefficients {N : Type u} [AddCommGroup N] [Module C N] (z : N)
    (a : ι → N) (b : ι → C) (hb : ∑ t, b t • a t = j₀ f ^ k • z) :
    ∃ (u : ι → A) (d : N), ∑ t, j₀ (u t) • a t = j₀ f ^ k • (z - j₀ f ^ k • d) := by
  choose u v hv using fun t => s.dense (b t) (k+k)
  refine ⟨u, ∑ t, v t • a t, ?_⟩
  rw [smul_sub, ← hb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [eq_sub_iff_add_eq, ← mul_smul, ← mul_smul, ← pow_add, ← hv, ← add_smul, add_sub_cancel]

include s in
private lemma match_cancel {a : X} {b : Y}
    (h : Match e (i₀ f ^ k • a) (j₀ f ^ k • b)) : Match e a b := by
  simp only [Match, one_tmul_smul, map_pow, s.eq, map_smul, (s.unit' k).smul_left_cancel] at h
  exact h

include s h in
private lemma approxVec (z : Y) : ∃ (a : X) (d : Y), Match e a (z - j₀ f ^ k • d) := by
  obtain ⟨u, d, hd⟩ := coefficients s z y (fun t => m t z) (h.right z)
  obtain ⟨v, hv⟩ := (s.unit.pow k).exists_right_inv
  refine ⟨v • ∑ t, i₀ (u t) • x t, d, match_cancel s (k := k) ?_⟩
  rw [← mul_smul, hv, one_smul, ← hd]
  have hx : ∀ t, e (1 ⊗ₜ[B] x t) = 1 ⊗ₜ[C] y t := h.vec
  simp only [Match, tmul_sum, one_tmul_smul, map_sum, map_smul, s.eq, hx]

private lemma form_comb {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (c : ι → R) (b : ι → M →ₗ[R] R) (z : S ⊗[R] M) :
    form S (∑ t, c t • b t) z = ∑ t, algebraMap R S (c t) * form S (b t) z := by
  have eq : form S (∑ t, c t • b t) = ∑ t, algebraMap R S (c t) • form S (b t) := by
    apply from_one
    intro a
    simp only [form_one, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, map_mul]
  rw [eq, LinearMap.sum_apply]
  rfl

private lemma form_smul {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (c : R) (b : M →ₗ[R] R) (z : S ⊗[R] M) :
    form S (c • b) z = algebraMap R S c * form S b z := by
  simpa using form_comb (fun _ : Unit => c) (fun _ => b) z

include s h in
private lemma approxDual (z : Y →ₗ[C] C) :
    ∃ (a : X →ₗ[B] B) (d : Y →ₗ[C] C), Dual e a (z - j₀ f ^ k • d) := by
  have hz : ∑ t, z (y t) • m t = j₀ f ^ k • z := by
    ext w
    have hw := congrArg z (h.right w)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm (m _ w)] using hw
  obtain ⟨u, d, hd⟩ := coefficients s z m (fun t => z (y t)) hz
  obtain ⟨v, hv⟩ := (s.unit.pow k).exists_right_inv
  refine ⟨v • ∑ t, i₀ (u t) • l t, d, fun w => ?_⟩
  apply (s.unit' k).mul_right_inj.mp
  rw [← map_pow, ← form_smul, ← hd, map_pow, ← s.eq, ← map_pow, ← form_smul, ← mul_smul,
    hv, one_smul, form_comb, form_comb]
  exact Finset.sum_congr rfl fun t _ => by rw [s.eq, h.covec t]
end Approximation

section Correction
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {κ : Type} [Fintype κ]

/-- Error in a proposed dual basis expansion. -/
private def err (a : κ → M) (b : κ → M →ₗ[R] R) : M →ₗ[R] M :=
  LinearMap.id - ∑ r, (b r).smulRight (a r)

private lemma err_apply (a : κ → M) (b : κ → M →ₗ[R] R) (z : M) :
    err a b z = z - ∑ r, b r z • a r := by
  simp only [err, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply]

private lemma err_dvd {a : κ → M} {b : κ → M →ₗ[R] R} (h : ∀ z, ∑ r, b r z • a r = z)
    (d : κ → M) (g : κ → M →ₗ[R] R) (c : R) (z : M) :
    ∃ w, c • w = err (fun r => a r - c • d r) (fun r => b r - c • g r) z := by
  refine ⟨∑ r, (g r z • a r + (b r z - c * g r z) • d r), ?_⟩
  rw [err_apply, Finset.smul_sum]
  conv_rhs => lhs; rw [← h z]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [smul_add, ← mul_smul, smul_comm c, smul_sub]
  simp only [sub_smul]
  abel

private lemma correct {c : R} (hc : Function.Injective (fun z : M => c • z))
    {x : ι → M} {l : ι → M →ₗ[R] R} (h : ∀ z, ∑ t, l t z • x t = c • z)
    {w : ι → M} {a : κ → M} {b : κ → M →ₗ[R] R} (hw : ∀ t, c • w t = err a b (x t))
    (z : M) : ∑ t, Sum.elim l b t z • Sum.elim w a t = (1 : R) • z := by
  rw [Fintype.sum_sum_type, one_smul]
  simp only [Sum.elim_inl, Sum.elim_inr]
  apply eq_sub_iff_add_eq.mp
  rw [← err_apply]
  apply hc
  dsimp only
  rw [← map_smul, ← h z, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [smul_comm, hw, map_smul]

private lemma match_err {e : D ⊗[B] X ≃ₗ[D] D ⊗[C] Y}
    {a : κ → X} {b : κ → Y} {u : κ → X →ₗ[B] B} {v : κ → Y →ₗ[C] C}
    (r : ∀ t, Match e (a t) (b t)) (t : ∀ i, Dual e (u i) (v i))
    {x : X} {y : Y} (p : Match e x y) : Match e (err a u x) (err b v y) := by
  unfold Match at *
  simp only [err_apply, tmul_sub, tmul_sum, one_tmul_smul, map_sub, map_sum, map_smul, p, r]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => by rw [(t i).eval p])
end Correction

/- Approximate a dual basis of Y, then correct its error on both pieces
using the compatible expression for multiplication by a power of f. -/
include s in
private theorem compatibleBasis [Module.Finite B X] [Module.Projective B X]
    [Module.Finite C Y] [Module.Projective C Y] :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (y : ι → Y) (l : ι → X →ₗ[B] B) (m : ι → Y →ₗ[C] C),
      Frame e x y l m 1 1 := by
  obtain ⟨k, n, x, y, l, m, h⟩ := scaledFrame s e
  obtain ⟨p, a, b, hab⟩ := dualBasis C Y
  choose u d hu using fun t => approxVec s h (a t)
  choose v g hv using fun t => approxDual s h (b t)
  let a' := fun t => a t - j₀ f ^ k • d t
  let b' := fun t => b t - j₀ f ^ k • g t
  obtain ⟨inv, hinv⟩ := (s.unit.pow k).exists_right_inv
  let w := fun t => inv • err u v (x t)
  have hw : ∀ t, i₀ f ^ k • w t = err u v (x t) := fun t => by
    unfold w
    rw [← mul_smul, hinv, one_smul]
  choose w' hw' using fun t => err_dvd hab d g (j₀ f ^ k) (y t)
  have hc : Function.Injective (fun z : Y => j₀ f ^ k • z) := by
    intro z z' he
    apply tensor_inj s.inj'
    simpa only [one_tmul_smul, map_pow, (s.unit' k).smul_left_cancel] using
      congrArg (fun y : Y => (1 : D) ⊗ₜ[C] y) he
  refine ⟨Fin n ⊕ Fin p, inferInstance, Sum.elim w u, Sum.elim w' a', Sum.elim l v,
    Sum.elim m b', ?_, ?_, correct (fun _ _ => (s.unit.pow k).smul_left_cancel.mp) h.left hw,
    correct hc h.right hw'⟩
  · rintro (t|t)
    · apply match_cancel s (k := k)
      simp only [Sum.elim_inl, hw, hw']
      exact match_err hu hv (h.vec t)
    · exact hu t
  · rintro (t|t)
    · exact h.covec t
    · exact hv t

section Descent
variable {M : Type u} [AddCommGroup M] [Module A M]

include s in
private lemma descendLinear (b : M →ₗ[A] B) (c : M →ₗ[A] C) (h : ∀ z, p₀ (b z) = q₀ (c z)) :
    ∃ u : M →ₗ[A] A, (∀ z, i₀ (u z) = b z) ∧ (∀ z, j₀ (u z) = c z) := by
  choose u hu hv using fun z => s.lift _ _ (h z)
  refine ⟨{ toFun := u, map_add' := ?_, map_smul' := ?_ }, hu, hv⟩
  · intro z w
    apply s.inj
    rw [hu, map_add, map_add, hu, hu]
  · intro a z
    apply s.inj
    rw [hu, map_smul, RingHom.id_apply, smul_eq_mul, map_mul, hu, Algebra.smul_def]

private lemma finite_of_dual {x : ι → M} {l : ι → M →ₗ[A] A}
    (h : ∀ z : M, ∑ t, l t z • x t = z) : Module.Finite A M ∧ Module.Projective A M := by
  let i : M →ₗ[A] ι → A := LinearMap.pi l
  let p : (ι → A) →ₗ[A] M := ∑ t, (LinearMap.proj t).smulRight (x t)
  have hid : ∀ m, p (i m) = m := fun m => by
    simp only [p, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact h m
  exact ⟨Module.Finite.of_surjective p (fun m => ⟨i m, hid m⟩),
    Module.Projective.of_split i p (LinearMap.ext hid)⟩

private lemma proj_bijective [Module A X] [IsScalarTower A B X]
    {z : ι → M} {u : ι → M →ₗ[A] A} (hz : ∀ w : M, ∑ t, u t w • z t = w)
    (p : M →ₗ[A] X) (l : ι → X →ₗ[B] B) (hl : ∀ t w, i₀ (u t w) = l t (p w))
    (h : ∀ x, ∑ t, l t x • p (z t) = (1 : B) • x) : Function.Bijective (p.liftBaseChange B) := by
  let r : X →ₗ[B] B ⊗[A] M := ∑ t, (l t).smulRight ((1 : B) ⊗ₜ[A] z t)
  have hr : ∀ x, r x = ∑ t, l t x • ((1 : B) ⊗ₜ[A] z t) := fun x => by
    simp only [r, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hid : r.comp (p.liftBaseChange B) = LinearMap.id := by
    apply from_one
    intro w
    simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_one_tmul, hr, ← hl, ← one_tmul_smul,
      ← tmul_sum, hz, LinearMap.id_apply]
  refine ⟨LinearMap.injective_of_comp_eq_id _ _ hid, fun x => ⟨r x, ?_⟩⟩
  simp only [hr, map_sum, map_smul, LinearMap.liftBaseChange_one_tmul, h, one_smul]

include s in
/-- Any module realizing the matching pairs for a square of scalars is finite projective
and the two projections exhibit extension of scalars. -/
theorem Square.matchingPairs [Module.Finite B X] [Module.Projective B X]
    [Module.Finite C Y] [Module.Projective C Y]
    [Module A X] [IsScalarTower A B X] [Module A Y] [IsScalarTower A C Y]
    (p : M →ₗ[A] X) (q : M →ₗ[A] Y) (hw : ∀ w, Match e (p w) (q w))
    (he : ∀ v w, p v = p w → q v = q w → v = w)
    (hl : ∀ x y, Match e x y → ∃ w, p w = x ∧ q w = y) :
    (Module.Finite A M ∧ Module.Projective A M) ∧
      Function.Bijective (p.liftBaseChange B) ∧ Function.Bijective (q.liftBaseChange C) := by
  obtain ⟨ι, hι, x, y, l, m, h⟩ := compatibleBasis s e
  choose z hx hy using fun t => hl _ _ (h.vec t)
  choose u hu hv using fun t => descendLinear s (((l t).restrictScalars A).comp p)
    (((m t).restrictScalars A).comp q) (fun w => (h.covec t).eval (hw w))
  change ∀ t w, i₀ (u t w) = l t (p w) at hu
  change ∀ t w, j₀ (u t w) = m t (q w) at hv
  have hz : ∀ w : M, ∑ t, u t w • z t = w := by
    intro w
    apply he
    · simp only [map_sum, map_smul, hx, ← IsScalarTower.algebraMap_smul B (u _ w), hu, h.left, one_smul]
    · simp only [map_sum, map_smul, hy, ← IsScalarTower.algebraMap_smul C (u _ w), hv, h.right, one_smul]
  exact ⟨finite_of_dual hz, proj_bijective hz p l hu (by simp only [hx]; exact h.left),
    proj_bijective hz q m hv (by simp only [hy]; exact h.right)⟩

/- On the module of pairs, descend each dual vector by the cartesian
property of the scalar square. The two projection maps recover the pieces. -/
include s in
private theorem effective [Module.Finite B X] [Module.Projective B X]
    [Module.Finite C Y] [Module.Projective C Y] :
    ∃ (M : ModuleCat.{u} A), finiteProjective A M ∧
      ∃ (a : B ⊗[A] M ≃ₗ[B] X) (b : C ⊗[A] M ≃ₗ[C] Y),
        ∀ z : M, Match e (a (1 ⊗ₜ[A] z)) (b (1 ⊗ₜ[A] z)) := by
  let := Module.compHom X i₀
  let := Module.compHom Y j₀
  let := IsScalarTower.of_compHom A B X
  let := IsScalarTower.of_compHom A C Y
  let P : Submodule A (X × Y) := {
    carrier := {w | Match e w.1 w.2}
    zero_mem' := by simp [Match]
    add_mem' := by
      intro v w hv hw
      change Match e (v.1 + w.1) (v.2 + w.2)
      change Match e v.1 v.2 at hv
      change Match e w.1 w.2 at hw
      unfold Match at *
      rw [tmul_add, tmul_add, map_add, hv, hw]
    smul_mem' := by
      intro a v hv
      change Match e (i₀ a • v.1) (j₀ a • v.2)
      change Match e v.1 v.2 at hv
      unfold Match at *
      rw [one_tmul_smul, one_tmul_smul, map_smul, s.eq, hv] }
  let p : P →ₗ[A] X := (LinearMap.fst A X Y).comp P.subtype
  let q : P →ₗ[A] Y := (LinearMap.snd A X Y).comp P.subtype
  obtain ⟨hP, hp, hq⟩ := s.matchingPairs e p q (fun w => w.property)
    (fun _ _ h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)) (fun x y h => ⟨⟨(x, y), h⟩, rfl, rfl⟩)
  refine ⟨ModuleCat.of A P, hP,
    LinearEquiv.ofBijective _ hp, LinearEquiv.ofBijective _ hq, ?_⟩
  intro w
  change Match e (p.liftBaseChange B (1 ⊗ₜ[A] (w : P))) (q.liftBaseChange C (1 ⊗ₜ[A] (w : P)))
  rw [LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul]
  exact (w : P).property
end Descent

section Maps
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- An iterated extension is generated by vectors of the form `1 ⊗ (1 ⊗ m)`. -/
private lemma nested_ext {Z : Type u} [AddCommGroup Z] [Module D Z]
    {g h : D ⊗[B] (B ⊗[A] M) →ₗ[D] Z}
    (H : ∀ m : M, g (1 ⊗ₜ[B] (1 ⊗ₜ[A] m)) = h (1 ⊗ₜ[B] (1 ⊗ₜ[A] m))) : g = h := by
  apply from_one
  intro w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul a m =>
    rw [show a ⊗ₜ[A] m = a • ((1 : B) ⊗ₜ[A] m) by rw [smul_tmul', smul_eq_mul, mul_one],
      one_tmul_smul, map_smul, map_smul, H]

variable (E : D ⊗[B] (B ⊗[A] N) ≃ₗ[D] D ⊗[C] (C ⊗[A] N))
    (hE : ∀ z : N, Match E (1 ⊗ₜ[A] z) (1 ⊗ₜ[A] z))

include s hE in
private lemma dual_form (r : N →ₗ[A] A) : Dual E (form B r) (form C r) := by
  have he : form D (form B r) = (form D (form C r)).comp E.toLinearMap := by
    apply nested_ext
    intro z
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, show E _ = _ from hE z]
    simp only [form_one, s.eq]
  intro z
  exact DFunLike.congr_fun he z

include s hE in
/-- In the two scalar extensions of a finite projective module, each matching pair
comes from a unique element of the module. -/
theorem Square.uniqueMatch [Module.Finite A N] [Module.Projective A N]
    (b : B ⊗[A] N) (c : C ⊗[A] N) (h : Match E b c) :
    ∃! z : N, (1 : B) ⊗ₜ[A] z = b ∧ (1 : C) ⊗ₜ[A] z = c := by
  obtain ⟨n, x, l, hl⟩ := dualBasis A N
  choose u hu hv using fun t => s.lift _ _ ((dual_form s E hE (l t)).eval h)
  have hb : (1 : B) ⊗ₜ[A] (∑ t, u t • x t) = b := by
    simp only [tmul_sum, one_tmul_smul, hu]
    exact expand hl b
  refine ⟨∑ t, u t • x t, ⟨hb, ?_⟩, fun w hw => tensor_inj s.inj (hw.1.trans hb.symm)⟩
  simp only [tmul_sum, one_tmul_smul, hv]
  exact expand hl c

private def coeff {R : Type u} [CommRing R] [Algebra A R]
    (g : R ⊗[A] M →ₗ[R] R ⊗[A] N) (r : N →ₗ[A] A) : M →ₗ[A] R :=
  (((form R r).comp g).restrictScalars A).comp (TensorProduct.mk A R M 1)

private lemma lift_eq {R : Type u} [CommRing R] [Algebra A R]
    (g : R ⊗[A] M →ₗ[R] R ⊗[A] N) {x : ι → N} {l : ι → N →ₗ[A] A}
    (h : ∀ z, ∑ t, l t z • x t = z) {u : ι → M →ₗ[A] A}
    (hu : ∀ t z, algebraMap A R (u t z) = coeff g (l t) z) :
    LinearMap.baseChange R (∑ t, (u t).smulRight (x t)) = g := by
  apply from_one
  intro z
  simp only [LinearMap.baseChange_tmul, LinearMap.sum_apply, LinearMap.smulRight_apply,
    tmul_sum, one_tmul_smul, hu]
  exact expand h (g (1 ⊗ₜ[A] z))

/- Descend morphisms one coordinate at a time in a dual basis of the target. -/
include s hE in
private lemma descendMap [Module.Finite A N] [Module.Projective A N]
    (g : B ⊗[A] M →ₗ[B] B ⊗[A] N) (h : C ⊗[A] M →ₗ[C] C ⊗[A] N)
    (hc : ∀ z : M, Match E (g (1 ⊗ₜ[A] z)) (h (1 ⊗ₜ[A] z))) :
    ∃ v : M →ₗ[A] N, v.baseChange B = g ∧ v.baseChange C = h := by
  obtain ⟨n, x, l, hl⟩ := dualBasis A N
  choose u hu hv using fun t => descendLinear s (coeff g (l t)) (coeff h (l t))
    (fun z => (dual_form s E hE (l t)).eval (hc z))
  exact ⟨_, lift_eq g hl hu, lift_eq h hl hv⟩
end Maps

end Patching

namespace Patching
open scoped ChangeOfRings
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (i : A →+* B) (j : A →+* C) (p : B →+* D) (q : C →+* D)
    (h : p.comp i = q.comp j)

/-- The generator in the extension of scalars. -/
private def gen (M : ModuleCat.{u} A) (m : M) : (ModuleCat.extendScalars i).obj M :=
  (1 : B) ⊗ₜ[A,i] m

private lemma eq_gen (a b : A →+* D) (h : a = b) (M : ModuleCat.{u} A) (m : M) :
    (eqToIso (congrArg (ModuleCat.extendScalars.{u}) h)).hom.app M (gen a M m) = gen b M m := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma overlap_gen (M : ModuleCat.{u} A) (m : M) :
    (overlapIso i j p q h).hom.app M (gen p _ (gen i M m)) = gen q _ (gen j M m) := by
  have hl : (ModuleCat.extendScalarsComp i p).hom.app M (gen (p.comp i) M m) =
      gen p _ (gen i M m) := ModuleCat.extendScalarsComp_hom_app_one_tmul i p M m
  have hr : (ModuleCat.extendScalarsComp j q).hom.app M (gen (q.comp j) M m) =
      gen q _ (gen j M m) := ModuleCat.extendScalarsComp_hom_app_one_tmul j q M m
  rw [← hl, ← hr]
  change (ModuleCat.extendScalarsComp j q).hom.app M
    ((eqToIso (congrArg (ModuleCat.extendScalars.{u}) h)).hom.app M
      ((ModuleCat.extendScalarsComp i p).inv.app M
        ((ModuleCat.extendScalarsComp i p).hom.app M (gen (p.comp i) M m)))) = _
  rw [← ModuleCat.comp_apply ((ModuleCat.extendScalarsComp i p).hom.app M), Iso.hom_inv_id_app,
    ModuleCat.id_apply, eq_gen _ _ h]

/-- The scalar hypotheses in the ring homomorphism convention of `ModuleCat`. -/
private def Conditions (f : A) : Prop :=
  let := i.toAlgebra
  let := j.toAlgebra
  let := p.toAlgebra
  let := q.toAlgebra
  Square f B C D

variable {i j p q} {f : A} (s : Conditions i j p q f)

include s h in
set_option backward.isDefEq.respectTransparency false in
private lemma faithful : (restrictBundles i j p q h).Faithful := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := p.toAlgebra
  let := q.toAlgebra
  change Square f B C D at s
  constructor
  intro M N g g' he
  have := N.property.1
  have := N.property.2
  apply ObjectProperty.hom_ext
  ext z
  apply tensor_inj s.inj
  exact congrArg (fun t => t.hom.left (gen i M.obj z)) he

include s h in
set_option backward.isDefEq.respectTransparency false in
private lemma full : (restrictBundles i j p q h).Full := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := p.toAlgebra
  let := q.toAlgebra
  change Square f B C D at s
  constructor
  intro M N g
  have := N.property.1
  have := N.property.2
  let E : D ⊗[B] (B ⊗[A] N.obj) ≃ₗ[D] D ⊗[C] (C ⊗[A] N.obj) :=
    ((overlapIso i j p q h).app N.obj).toLinearEquiv
  let l : B ⊗[A] M.obj →ₗ[B] B ⊗[A] N.obj := g.hom.left.hom
  let r : C ⊗[A] M.obj →ₗ[C] C ⊗[A] N.obj := g.hom.right.hom
  have he : ∀ z : N.obj, Match E (1 ⊗ₜ[A] z) (1 ⊗ₜ[A] z) := overlap_gen i j p q h N.obj
  have hw : ∀ z : M.obj, Match E (l (1 ⊗ₜ[A] z)) (r (1 ⊗ₜ[A] z)) := by
    intro z
    have H := CategoryTheory.congr_fun g.hom.w (gen p _ (gen i M.obj z))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at H
    change _ = (ModuleCat.extendScalars q).map g.hom.right
      ((overlapIso i j p q h).hom.app M.obj (gen p _ (gen i M.obj z))) at H
    rw [overlap_gen] at H
    exact H
  obtain ⟨v, hv, hv'⟩ := descendMap s E he l r hw
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom v), ObjectProperty.hom_ext _ ?_⟩
  apply Comma.hom_ext
  · apply ModuleCat.hom_ext
    exact hv
  · apply ModuleCat.hom_ext
    exact hv'

include s h in
set_option backward.isDefEq.respectTransparency false in
private lemma essSurj : (restrictBundles i j p q h).EssSurj := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := p.toAlgebra
  let := q.toAlgebra
  change Square f B C D at s
  constructor
  intro T
  have := T.property.1.1
  have := T.property.1.2
  have := T.property.2.1.1
  have := T.property.2.1.2
  have := T.property.2.2
  let E : D ⊗[B] T.obj.left ≃ₗ[D] D ⊗[C] T.obj.right := (asIso T.obj.hom).toLinearEquiv
  obtain ⟨M, hM, a, b, hab⟩ := effective s E
  refine ⟨⟨M, hM⟩, ⟨ObjectProperty.isoMk _ (Comma.isoMk a.toModuleIso b.toModuleIso ?_)⟩⟩
  apply ModuleCat.hom_ext
  apply nested_ext (A := A) (B := B) (M := M)
  intro z
  change E (1 ⊗ₜ[B] a (1 ⊗ₜ[A] z)) =
    (ModuleCat.extendScalars q).map b.toModuleIso.hom
    ((overlapIso i j p q h).hom.app M (gen p _ (gen i M z)))
  rw [overlap_gen]
  exact hab z

private theorem conditions {f : A} (hf : IsRegular f) :
    Conditions (algebraMap A (Localization.Away f)) (algebraMap A (Completion f))
      (toPuncture f) (algebraMap (Completion f) (Puncture f)) f := by
  let := (toPuncture f).toAlgebra
  have hs := canonical hf (regular f hf) (square f) (approx f) (reflect f)
  unfold Conditions
  dsimp only
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap, toAlgebra_algebraMap]
  exact hs

end Patching

open Patching in
/-- Beauville–Laszlo patching for finite projective modules. -/
theorem vectorBundlePatching : VectorBundlePatchingStatement.{u} := by
  intro A _ f hf
  have hs := conditions hf
  exact ⟨faithful (square f) hs, full (square f) hs, essSurj (square f) hs⟩

end Langlands.CommutativeAlgebra.BeauvilleLaszlo
