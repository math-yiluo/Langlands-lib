import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Transport of adic completions along an algebra equivalence -/

universe u v w

noncomputable section

namespace Langlands.AlgebraicGeometry

open AdicCompletion

variable {k : Type u} {A : Type v} {B : Type w} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

private theorem factor_evalₐ_eq_evalₐ {I : Ideal A} {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on I A with
  | h a =>
    simp only [AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I h a

private def completionQuotientAlgHom (e : A ≃ₐ[k] B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map (e : A →+* B)) (n : ℕ) : AdicCompletion I A →ₐ[k] B ⧸ J ^ n :=
  (Ideal.quotientEquivAlg (I ^ n) (J ^ n) e (by rw [Ideal.map_pow, h])).toAlgHom.comp
    ((AdicCompletion.evalₐ I n).restrictScalars k)

private theorem completionQuotientAlgHom_compatible (e : A ≃ₐ[k] B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map (e : A →+* B)) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hmn)).comp
        (completionQuotientAlgHom e I J h n) = completionQuotientAlgHom e I J h m := by
  let E (n : ℕ) := Ideal.quotientEquivAlg (I ^ n) (J ^ n) e (by rw [Ideal.map_pow, h])
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hmn)
    (E n (AdicCompletion.evalₐ I n x)) = E m (AdicCompletion.evalₐ I m x)
  rw [← factor_evalₐ_eq_evalₐ (k := k) hmn x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha]
  rfl

private def completionAlgHomOfEquiv (e : A ≃ₐ[k] B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map (e : A →+* B)) : AdicCompletion I A →ₐ[k] AdicCompletion J B :=
  AdicCompletion.liftAlgHom J (completionQuotientAlgHom e I J h)
    (completionQuotientAlgHom_compatible e I J h)

private theorem eval_completionAlgHomOfEquiv (e : A ≃ₐ[k] B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map (e : A →+* B)) (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (completionAlgHomOfEquiv e I J h x) =
      Ideal.quotientEquivAlg (I ^ n) (J ^ n) e (by rw [Ideal.map_pow, h]) (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftAlgHom J (completionQuotientAlgHom e I J h)
    (completionQuotientAlgHom_compatible e I J h) n x

/-- An equivalence taking one ideal onto another induces an equivalence of their adic
completions over the common coefficient ring. -/
def completionAlgEquivOfEquiv (e : A ≃ₐ[k] B) (I : Ideal A) (J : Ideal B)
    (h : J = I.map (e : A →+* B)) : AdicCompletion I A ≃ₐ[k] AdicCompletion J B := by
  have h' : I = J.map (e.symm : B →+* A) := by
    have he : (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id A :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rw [h, Ideal.map_map]
    rw [he, Ideal.map_id]
  refine
    { completionAlgHomOfEquiv e I J h with
      invFun := completionAlgHomOfEquiv e.symm J I h'
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change completionAlgHomOfEquiv e.symm J I h' (completionAlgHomOfEquiv e I J h x) = x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [eval_completionAlgHomOfEquiv, eval_completionAlgHomOfEquiv]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    rw [← ha, Ideal.quotientEquivAlg_mk, Ideal.quotientEquivAlg_mk, AlgEquiv.symm_apply_apply]
  · intro x
    change completionAlgHomOfEquiv e I J h (completionAlgHomOfEquiv e.symm J I h' x) = x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [eval_completionAlgHomOfEquiv, eval_completionAlgHomOfEquiv]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
    rw [← ha, Ideal.quotientEquivAlg_mk, Ideal.quotientEquivAlg_mk, AlgEquiv.apply_symm_apply]

/-- An equivalence of local algebras induces an equivalence of their maximal-ideal
adic completions. -/
def maximalIdealCompletionAlgEquiv (e : A ≃ₐ[k] B) [IsLocalRing A] [IsLocalRing B] :
    AdicCompletion (IsLocalRing.maximalIdeal A) A ≃ₐ[k]
      AdicCompletion (IsLocalRing.maximalIdeal B) B := by
  haveI : IsLocalHom (e : A →+* B) := ⟨fun a ha ↦ by
    have h := ha.map (e.symm : B →+* A)
    change IsUnit (e.symm (e a)) at h
    simpa only [e.symm_apply_apply] using h⟩
  apply completionAlgEquivOfEquiv e
  rw [← IsLocalRing.maximalIdeal_comap (e : A →+* B)]
  exact (Ideal.map_comap_of_surjective (e : A →+* B) e.surjective (IsLocalRing.maximalIdeal B)).symm

end Langlands.AlgebraicGeometry
