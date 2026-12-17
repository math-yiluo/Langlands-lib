import Langlands.Ngo.ToralQuotient
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Descent of divisibility from the root hyperplanes -/

noncomputable section
universe u v
open scoped TensorProduct

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Flat
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private lemma tmul_zero {C : Type u} [CommRing C] [Algebra R C]
    (d : R) (a : A) (ha : algebraMap R (C ⊗[R] A) d ∣ (1 : C) ⊗ₜ[R] a) :
    a ⊗ₜ[R] (1 : C ⧸ Ideal.span {algebraMap R C d}) = 0 := by
  let I := Ideal.span {algebraMap R C d}
  let f := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R A)
  have hd : Ideal.Quotient.mkₐ R I (algebraMap R C d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  obtain ⟨z, hz⟩ := ha
  have h := congrArg f hz
  rw [map_mul, Algebra.TensorProduct.algebraMap_apply] at h
  unfold f at h
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    hd, TensorProduct.zero_tmul, zero_mul, map_one, AlgHom.id_apply] at h
  apply (TensorProduct.comm R A (C ⧸ I)).injective
  rw [TensorProduct.comm_tmul, map_zero]
  exact h

/-- A finite family detecting divisibility by `d` still detects it after
any flat change of the ground ring. -/
theorem flat_dvd [Module.Flat R A] {ι : Type v} [Finite ι] (d : R)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    (detect : ∀ r : R, (∀ i, algebraMap R (C i) d ∣ algebraMap R (C i) r) → d ∣ r)
    (a : A) (ha : ∀ i, algebraMap R (C i ⊗[R] A) d ∣ (1 : C i) ⊗ₜ[R] a) :
    algebraMap R A d ∣ a := by
  classical
  let := Fintype.ofFinite ι
  let Q (i : ι) := C i ⧸ Ideal.span {algebraMap R (C i) d}
  let f : R →ₗ[R] R := d • LinearMap.id
  let g : R →ₗ[R] (∀ i, Q i) :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R (C i) d})).toLinearMap.comp
      (Algebra.linearMap R (C i))
  have hg (r : R) (i : ι) : g r i = 0 ↔ algebraMap R (C i) d ∣ algebraMap R (C i) r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hex : Function.Exact f g := by
    intro r
    constructor
    · intro h
      obtain ⟨s, hs⟩ := detect r fun i => (hg r i).mp (congrFun h i)
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, rfl⟩
      funext i
      apply (hg _ i).mpr
      change algebraMap R (C i) d ∣ algebraMap R (C i) (d * s)
      rw [map_mul]
      exact dvd_mul_right _ _
  have hz : g.lTensor A (a ⊗ₜ[R] 1) = 0 := by
    apply (TensorProduct.piRight R R A Q).injective
    rw [LinearMap.lTensor_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, map_zero]
    funext i
    change a ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {algebraMap R (C i) d})
      (algebraMap R (C i) 1) = 0
    rw [map_one, map_one]
    exact tmul_zero d a (ha i)
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact A hex _).mp hz
  unfold f at hz
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply] at hz
  have h := congrArg (TensorProduct.rid R A) hz
  rw [map_smul, TensorProduct.rid_tmul, one_smul, Algebra.smul_def] at h
  exact ⟨_, h.symm⟩

end Flat

section Product

variable {S : Type u} [CommRing S] [IsDomain S] {ι : Type v}
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)]
    [∀ i, Module.Flat S (C i)] (l : ι → S)

private lemma cancel {B : Type u} [CommRing B] [Algebra S B] [Module.Flat S B]
    {x y z : S} (hx : x ≠ 0)
    (h : algebraMap S B (x * y) ∣ algebraMap S B (x * z)) :
    algebraMap S B y ∣ algebraMap S B z := by
  obtain ⟨a, ha⟩ := h
  rw [map_mul, map_mul, mul_assoc] at ha
  refine ⟨a, ?_⟩
  apply Module.Flat.isSMulRegular_of_isRegular (M := B) (isRegular_iff_ne_zero.mpr hx)
  simpa only [Algebra.smul_def] using ha

private lemma factor_dvd (hn : ∀ i, l i ≠ 0)
    (hd : ∀ i (s : S), algebraMap S (C i) (l i) ∣ algebraMap S (C i) s → l i ∣ s)
    (d e : S)
    (he : ∀ s : S, (∀ i, algebraMap S (C i) e ∣ algebraMap S (C i) s) → e ∣ s)
    (j : ι) (hj : d = l j * e) (s : S)
    (hs : ∀ i, algebraMap S (C i) d ∣ algebraMap S (C i) s) : d ∣ s := by
  subst d
  obtain ⟨z, rfl⟩ := hd j s (dvd_trans (map_dvd _ (dvd_mul_right _ _)) (hs j))
  exact mul_dvd_mul_left _ (he z fun i => cancel (hn j) (hs i))

/-- A flat family detecting each factor separately detects all powers
of the product, including repeated factors. -/
theorem product_dvd (hn : ∀ i, l i ≠ 0)
    (hd : ∀ i (s : S), algebraMap S (C i) (l i) ∣ algebraMap S (C i) s → l i ∣ s)
    (I : Finset ι) (n : ℕ) (s : S)
    (hs : ∀ i, algebraMap S (C i) ((∏ j ∈ I, l j) ^ n) ∣ algebraMap S (C i) s) :
    (∏ j ∈ I, l j) ^ n ∣ s := by
  classical
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    let d := (∏ j ∈ I, l j) ^ n
    have aux (J : Finset ι) (s : S)
        (hs : ∀ i, algebraMap S (C i) ((∏ j ∈ J, l j) * d) ∣ algebraMap S (C i) s) :
        (∏ j ∈ J, l j) * d ∣ s := by
      induction J using Finset.induction_on generalizing s with
      | empty =>
        rw [Finset.prod_empty, one_mul] at hs ⊢
        exact ih s hs
      | @insert j J hj hJ =>
        exact factor_dvd C l hn hd _ _ hJ j (by rw [Finset.prod_insert hj, mul_assoc]) s hs
    rw [pow_succ'] at hs ⊢
    exact aux I s hs

end Product

/-- A faithfully flat extension of the localization at a principal prime
still detects membership in that prime. -/
theorem detect_atPrime {S : Type u} [CommRing S] (d : S)
    [(Ideal.span {d}).IsPrime] (L C : Type u) [CommRing L] [CommRing C]
    [Algebra S L] [IsLocalization.AtPrime L (Ideal.span {d})]
    [Algebra S C] [Algebra L C] [IsScalarTower S L C] [Module.FaithfullyFlat L C]
    (s : S) (h : algebraMap S C d ∣ algebraMap S C s) : d ∣ s := by
  by_contra hn
  have hs : IsUnit (algebraMap S L s) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff L (Ideal.span {d}) s).mpr
      (show s ∉ Ideal.span {d} from fun hm => hn (Ideal.mem_span_singleton.mp hm))
  rw [IsScalarTower.algebraMap_apply S L C, IsScalarTower.algebraMap_apply S L C] at h
  have hd := isUnit_of_dvd_unit h (hs.map (algebraMap L C))
  rw [isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff L (Ideal.span {d})] at hd
  exact hd (Ideal.mem_span_singleton.mpr dvd_rfl)

section Toral

variable {k : Type u} [Field k] {ι : Type v} [Finite ι] {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    [IsDomain (toralAlgebra k X)]

local notation "S" => toralAlgebra k X
local notation "R" => toralInvariants k P
local notation "D" => rootDiscriminant k P

omit [Finite ι] in
private theorem invariant_dvd {d r : R} (hd : d.val ≠ 0) (h : d.val ∣ r.val) : d ∣ r := by
  obtain ⟨q, hq⟩ := h
  have ht : q ∈ toralInvariants k P := by
    intro w
    apply mul_left_cancel₀ hd
    have hw := congrArg (toralAction k P w) hq
    rw [r.property, map_mul, d.property] at hw
    exact hw.symm.trans hq
  exact ⟨⟨q, ht⟩, Subtype.ext hq⟩

/-- Detect divisibility by a power of the discriminant in the invariant
ring by checking one flat extension of the toral algebra per root. -/
theorem discriminant_dvd (hn : ∀ i, toralLinear k (P.root i) ≠ 0)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)]
    [∀ i, Module.Flat S (C i)]
    (hd : ∀ i (s : S), algebraMap S (C i) (toralLinear k (P.root i)) ∣ algebraMap S (C i) s →
      toralLinear k (P.root i) ∣ s)
    (n : ℕ) (r : R)
    (hr : ∀ i, algebraMap S (C i) ((D).val ^ n) ∣ algebraMap S (C i) r.val) :
    D ^ n ∣ r := by
  let := Fintype.ofFinite ι
  apply invariant_dvd
  · change ((D).val ^ n : S) ≠ 0
    rw [rootDiscriminant_val]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)
  · change (D).val ^ n ∣ r.val
    rw [rootDiscriminant_val]
    apply product_dvd C (fun i => toralLinear k (P.root i)) hn hd
    rwa [rootDiscriminant_val] at hr

end Toral
end Langlands.Ngo.Cameral.Wall
