import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Mathlib.Algebra.Field.Equiv

/-! # Split coefficient coordinates for unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n)

/-- Coefficient coordinates in which scalars are diagonal and conjugation exchanges the factors. -/
structure SplitCoefficients where
  ringEquiv : C.M ≃+* S × S
  scalar_apply (s : S) : ringEquiv (C.scalar s) = (s, s)
  conjugation_apply (x : C.M) :
    ringEquiv (C.unitary.coefficientConjugation x) = (ringEquiv x).swap

namespace SplitCoefficients

variable {C} (P : C.SplitCoefficients)

/-- The idempotent selecting the first copy of the multiplier algebra. -/
def idempotent : C.M := P.ringEquiv.symm (1, 0)

@[simp] theorem ringEquiv_idempotent : P.ringEquiv P.idempotent = (1, 0) :=
  P.ringEquiv.apply_symm_apply _

@[simp] theorem ringEquiv_compl_idempotent : P.ringEquiv (1 - P.idempotent) = (0, 1) := by
  rw [map_sub, map_one, P.ringEquiv_idempotent]
  apply Prod.ext
  · change (1 : S) - 1 = 0
    exact sub_self _
  · change (1 : S) - 0 = 1
    exact sub_zero _

private theorem continuous_conjugation : Continuous C.unitary.coefficientConjugation :=
  continuous_pi fun w => (C.unitary.continuous_c w).comp (continuous_apply (C.unitary.bar w))

/-- The coordinate ring equivalence is a homeomorphism for the given product topology. -/
def homeomorph : C.M ≃ₜ S × S where
  toEquiv := P.ringEquiv.toEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr
      have he (x : C.M) : C.scalar (P.ringEquiv x).1 =
          P.idempotent * x + C.unitary.coefficientConjugation (P.idempotent * x) := by
        apply P.ringEquiv.injective
        rw [P.scalar_apply, map_add, P.conjugation_apply, map_mul, P.ringEquiv_idempotent]
        apply Prod.ext <;> simp [Prod.swap]
      change Continuous (fun x : C.M => C.scalar (P.ringEquiv x).1)
      simp only [he]
      have hc := (continuous_const (y := P.idempotent)).mul continuous_id
      exact hc.add ((continuous_conjugation (C := C)).comp hc)
    · apply C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr
      have he (x : C.M) : C.scalar (P.ringEquiv x).2 =
          (1 - P.idempotent) * x + C.unitary.coefficientConjugation ((1 - P.idempotent) * x) := by
        apply P.ringEquiv.injective
        rw [P.scalar_apply, map_add, P.conjugation_apply, map_mul, P.ringEquiv_compl_idempotent]
        apply Prod.ext <;> simp [Prod.swap]
      change Continuous (fun x : C.M => C.scalar (P.ringEquiv x).2)
      simp only [he]
      have hc := (continuous_const (y := 1 - P.idempotent)).mul continuous_id
      exact hc.add ((continuous_conjugation (C := C)).comp hc)
  continuous_invFun := by
    have he (p : S × S) : P.ringEquiv.symm p =
        C.scalar p.1 * P.idempotent + C.scalar p.2 * (1 - P.idempotent) := by
      apply P.ringEquiv.injective
      rw [P.ringEquiv.apply_symm_apply, map_add, map_mul, map_mul, P.scalar_apply, P.scalar_apply,
        P.ringEquiv_idempotent, P.ringEquiv_compl_idempotent]
      ext <;> simp
    change Continuous (fun p : S × S => P.ringEquiv.symm p)
    simp only [he]
    have hc := C.scalar_closedEmbedding.continuous
    exact ((hc.comp continuous_fst).mul continuous_const).add
      ((hc.comp continuous_snd).mul continuous_const)

end SplitCoefficients

section Field

variable {F : Type*} [Field F] [TopologicalSpace F] (C : SimilitudeModel F n)

private theorem nonempty_components : Nonempty C.unitary.W := by
  by_contra h
  apply (zero_ne_one : (0 : F) ≠ 1)
  apply C.scalar_closedEmbedding.injective
  exact funext fun w => (h ⟨w⟩).elim

/-- The involution acts transitively on the component indices over a field. -/
theorem eq_or_eq_bar (w k : C.unitary.W) : k = w ∨ k = C.unitary.bar w := by
  classical
  let e : C.M := fun i => if i = w ∨ i = C.unitary.bar w then 1 else 0
  have horbit (i : C.unitary.W) :
      (C.unitary.bar i = w ∨ C.unitary.bar i = C.unitary.bar w) ↔
        (i = w ∨ i = C.unitary.bar w) := by
    constructor
    · rintro (hi | hi)
      · exact Or.inr (by simpa only [C.unitary.bar_involutive i] using congrArg C.unitary.bar hi)
      · exact Or.inl (C.unitary.bar_involutive.injective hi)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (C.unitary.bar_involutive w)
  have he : C.unitary.coefficientConjugation e = e := by
    funext i
    change C.unitary.c i (e (C.unitary.bar i)) = e i
    by_cases hi : i = w ∨ i = C.unitary.bar w
    · simp [e, hi, (horbit i).2 hi]
    · simp [e, hi, mt (horbit i).1 hi]
  obtain ⟨a, ha⟩ := (C.fixedCoefficients e).mp he
  let f := (Pi.evalRingHom C.unitary.B w).comp C.scalar
  have hwa : f a = 1 := by
    change C.scalar a w = 1
    simp [ha, e]
  have ha1 : a = 1 := f.injective (hwa.trans (map_one f).symm)
  have hk : e k = 1 := by rw [← ha, ha1, map_one]; rfl
  by_contra hn
  exact zero_ne_one (by simpa only [e, ite_eq_right hn] using hk)

private def scalarCoordinate (i : C.unitary.W) (hi : C.unitary.bar i ≠ i) : F ≃+* C.unitary.B i := by
  classical
  let f := (Pi.evalRingHom C.unitary.B i).comp C.scalar
  refine RingEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro x
  let y : C.M := Pi.single i x
  let c := C.unitary.coefficientConjugation
  have hy : c (y + c y) = y + c y := by
    rw [map_add, show c (c y) = y from funext (C.unitary.c_involutive y), add_comm]
  obtain ⟨a, ha⟩ := (C.fixedCoefficients _).mp hy
  refine ⟨a, ?_⟩
  change C.scalar a i = x
  rw [ha]
  change y i + C.unitary.c i (y (C.unitary.bar i)) = x
  have hybar : y (C.unitary.bar i) = 0 := Pi.single_eq_of_ne hi x
  simp [hybar, y]

@[simp] private theorem scalarCoordinate_apply (i : C.unitary.W) (hi : C.unitary.bar i ≠ i)
    (s : F) : C.scalarCoordinate i hi s = C.scalar s i := rfl

/-- Two exchanged field coordinates identify the coefficient algebra with `F × F`. -/
def splitCoefficients (w : C.unitary.W) (hw : C.unitary.bar w ≠ w) : C.SplitCoefficients := by
  classical
  have hb : C.unitary.bar (C.unitary.bar w) ≠ C.unitary.bar w := by
    rw [C.unitary.bar_involutive w]
    exact Ne.symm hw
  let a := C.scalarCoordinate w hw
  let b := C.scalarCoordinate (C.unitary.bar w) hb
  let f := (a.symm.toRingHom.comp (Pi.evalRingHom C.unitary.B w)).prod
    (b.symm.toRingHom.comp (Pi.evalRingHom C.unitary.B (C.unitary.bar w)))
  have hf (x : C.M) : f x = (a.symm (x w), b.symm (x (C.unitary.bar w))) := rfl
  have he : Function.Bijective f := by
    constructor
    · intro x y heq
      rw [hf, hf] at heq
      have h₁ := a.symm.injective (congrArg Prod.fst heq)
      have h₂ := b.symm.injective (congrArg Prod.snd heq)
      funext k
      rcases C.eq_or_eq_bar w k with rfl | rfl
      · exact h₁
      · exact h₂
    · intro p
      refine ⟨Pi.single w (a p.1) + Pi.single (C.unitary.bar w) (b p.2), ?_⟩
      rw [hf]
      apply Prod.ext
      · change a.symm (Pi.single w (a p.1) w + Pi.single (C.unitary.bar w) (b p.2) w) = p.1
        rw [Pi.single_eq_of_ne (Ne.symm hw) (b p.2)]
        simp
      · change b.symm (Pi.single w (a p.1) (C.unitary.bar w) +
            Pi.single (C.unitary.bar w) (b p.2) (C.unitary.bar w)) = p.2
        rw [Pi.single_eq_of_ne hw (a p.1)]
        simp
  let e := RingEquiv.ofBijective f he
  refine ⟨e, ?_, ?_⟩
  · intro s
    change f (C.scalar s) = _
    rw [hf]
    exact Prod.ext (a.symm_apply_apply s) (b.symm_apply_apply s)
  · intro x
    change f (C.unitary.coefficientConjugation x) = (f x).swap
    rw [hf, hf]
    have hfixed (s : F) := (C.fixedCoefficients (C.scalar s)).mpr ⟨s, rfl⟩
    refine Prod.ext (a.injective ?_) (b.injective ?_)
    · change a (a.symm (C.unitary.c w (x (C.unitary.bar w)))) = a (b.symm (x (C.unitary.bar w)))
      rw [a.apply_symm_apply]
      have h := congrFun (hfixed (b.symm (x (C.unitary.bar w)))) w
      change C.unitary.c w (b (b.symm (x (C.unitary.bar w)))) = a (b.symm (x (C.unitary.bar w))) at h
      rwa [b.apply_symm_apply] at h
    · change b (b.symm (C.unitary.c (C.unitary.bar w) (x (C.unitary.bar (C.unitary.bar w))))) =
        b (a.symm (x w))
      rw [b.apply_symm_apply]
      have h := congrFun (hfixed (a.symm (x w))) (C.unitary.bar w)
      change C.unitary.c (C.unitary.bar w) (C.scalar (a.symm (x w)) (C.unitary.bar (C.unitary.bar w))) =
        b (a.symm (x w)) at h
      have hww := C.unitary.bar_involutive w
      -- Use the same change of index for both sides of the component equation.
      have heq : ∀ i (hi : i = w) (c : C.unitary.B i ≃+* C.unitary.B (C.unitary.bar w)),
          c (C.scalar (a.symm (x w)) i) = c (x i) := by
        intro i hi c
        subst i
        exact congrArg c (a.apply_symm_apply (x w))
      exact (heq _ hww _).symm.trans h

/-- The split coefficient case is exactly the complement of the field case. -/
theorem nonempty_splitCoefficients_iff : Nonempty C.SplitCoefficients ↔ ¬ IsField C.M := by
  classical
  constructor
  · rintro ⟨P⟩ h
    have h' := (P.ringEquiv.toMulEquiv.isField_congr).mp h
    have hne : ((1, 0) : F × F) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
    obtain ⟨b, hb⟩ := h'.mul_inv_cancel hne
    have hs := congrArg Prod.snd hb
    change 0 * b.2 = 1 at hs
    exact (zero_ne_one : (0 : F) ≠ 1) ((zero_mul _).symm.trans hs)
  · intro h
    obtain ⟨w⟩ := C.nonempty_components
    by_cases hw : C.unitary.bar w = w
    · exfalso
      apply h
      let f := Pi.evalRingHom C.unitary.B w
      have hf : Function.Bijective f := ⟨by
        intro x y hxy
        funext k
        have hk : k = w := by simpa [hw] using C.eq_or_eq_bar w k
        subst k
        exact hxy, RingHomSurjective.is_surjective⟩
      exact (RingEquiv.ofBijective f hf).toMulEquiv.isField_congr.mpr (Field.toIsField _)
    · exact ⟨C.splitCoefficients w hw⟩

end Field

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The base coefficient algebra admits split coordinates compatible with scalars and conjugation. -/
def IsSplit : Prop := Nonempty D.base.SplitCoefficients

theorem isSplit_iff_not_isField : D.IsSplit ↔ ¬ IsField D.base.M :=
  D.base.nonempty_splitCoefficients_iff

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
