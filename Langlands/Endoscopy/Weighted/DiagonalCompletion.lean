import Langlands.Endoscopy.Weighted.DiagonalMarkedSeries
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # The completed local rings at the marked quotient places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open PowerSeries

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

section
variable {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
  [IsAdicComplete J B] (f : A →+* B)

private theorem completion_equiv_of_quotients
    (hpre : ∀ m a, f a ∈ J ^ m ↔ a ∈ I ^ m)
    (happrox : ∀ m b, ∃ a, f a - b ∈ J ^ m) :
    ∃ e : AdicCompletion I A ≃+* B, ∀ a, e (AdicCompletion.of I A a) = f a := by
  have hq (m : ℕ) : ∃ e : (A ⧸ I ^ m) ≃+* (B ⧸ J ^ m),
      ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
    have hle : I ^ m ≤ (J ^ m).comap f := fun a => (hpre m a).mpr
    let q := Ideal.quotientMap (J ^ m) f hle
    have hi : Function.Injective q := Ideal.quotientMap_injective' (fun a => (hpre m a).mp)
    have hs : Function.Surjective q := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := happrox m b
      exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.mpr ha⟩
    exact ⟨RingEquiv.ofBijective q ⟨hi, hs⟩, fun _ => rfl⟩
  choose e he using hq
  have compat {m n : ℕ} (h : m ≤ n) (x : A ⧸ I ^ n) :
      Ideal.Quotient.factorPow J h (e n x) = e m (Ideal.Quotient.factorPow I h x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he]
    exact (he m a).symm
  let F := fun n => (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom
  have hF : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (F n) = F m := by
    intro m n h
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J h (e n (AdicCompletion.evalₐ I n x)) =
      e m (AdicCompletion.evalₐ I m x)
    rw [compat]
    congr 1
    induction x using AdicCompletion.induction_on I A with
    | h a =>
      rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
      exact AdicCompletion.Ideal.mk_eq_mk I h a
  let g := IsAdicComplete.liftRingHom J F hF
  have hg (n : ℕ) (x : AdicCompletion I A) :
      Ideal.Quotient.mk (J ^ n) (g x) = e n (AdicCompletion.evalₐ I n x) :=
    IsAdicComplete.mk_liftRingHom J F hF n x
  have hi : Function.Injective g := by
    intro x y hxy
    apply AdicCompletion.ext_evalₐ
    intro n
    apply (e n).injective
    rw [← hg, ← hg, hxy]
  have sep {x y : B} (h : ∀ n, Ideal.Quotient.mk (J ^ n) x = Ideal.Quotient.mk (J ^ n) y) :
      x = y := by
    apply (AdicCompletion.ofAlgEquiv J).injective
    apply AdicCompletion.ext_evalₐ
    intro n
    simpa only [AdicCompletion.ofAlgEquiv_apply, AdicCompletion.evalₐ_of] using h n
  have hs : Function.Surjective g := by
    let G := fun n => (e n).symm.toRingHom.comp (Ideal.Quotient.mk (J ^ n))
    have hG : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow I h).comp (G n) = G m := by
      intro m n h
      apply RingHom.ext
      intro b
      apply (e m).injective
      change e m (Ideal.Quotient.factorPow I h ((e n).symm (Ideal.Quotient.mk _ b))) =
        e m ((e m).symm (Ideal.Quotient.mk _ b))
      rw [← compat, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      rfl
    intro b
    refine ⟨AdicCompletion.liftRingHom I G hG b, sep (fun n => ?_)⟩
    rw [hg, AdicCompletion.evalₐ_liftRingHom]
    exact (e n).apply_symm_apply _
  refine ⟨RingEquiv.ofBijective g ⟨hi, hs⟩, fun a => sep (fun n => ?_)⟩
  change Ideal.Quotient.mk _ (g (AdicCompletion.of I A a)) = _
  rw [hg, AdicCompletion.evalₐ_of, he]

end

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

private theorem exists_markedCompletion :
    ∃ e : AdicCompletion (P.markedPoint s).basePlace (P.deckFixed s) ≃+* PowerSeries k,
      ∀ a, e (AdicCompletion.of _ _ a) = P.markedSeries s a := by
  apply completion_equiv_of_quotients _ (Ideal.span {X}) (P.markedSeries s).toRingHom
  · intro m a
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact P.markedSeries_dvd_iff s a m
  · intro m b
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact P.markedSeries_approx s b m

/-- Identification of the completion with the power series ring in the marked parameter. -/
def markedCompletion :
    AdicCompletion (P.markedPoint s).basePlace (P.deckFixed s) ≃ₐ[k] PowerSeries k where
  __ := (P.exists_markedCompletion s).choose
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k (P.deckFixed s)]
    exact ((P.exists_markedCompletion s).choose_spec _).trans ((P.markedSeries s).commutes c)

theorem markedCompletion_of (a : P.deckFixed s) :
    P.markedCompletion s (AdicCompletion.of _ _ a) = P.markedSeries s a :=
  (P.exists_markedCompletion s).choose_spec a

end Langlands.Endoscopy.Weighted.DiagonalPencil
