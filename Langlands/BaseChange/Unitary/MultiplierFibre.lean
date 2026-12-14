import Langlands.BaseChange.Unitary.MultiplierPresentation

/-! # The coefficient orbit over a multiplier factor -/

set_option autoImplicit false
noncomputable section

universe r s u v a b
namespace Langlands.BaseChange.Unitary.MultiplierPresentation

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {S : Type s} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (D : MultiplierPresentation.{r,s,a,b} F S) (C : SimilitudeModel.{u,v} S n)
  [DecidableEq D.P.I]

theorem exists_fibre (w : C.unitary.W) : ∃ i, C.scalar (D.equiv (Pi.single i 1)) w = 1 :=
  (D.model C).exists_scalarAt_single_one w

theorem unique_factor {i j : D.P.I} {w : C.unitary.W}
    (hi : C.scalar (D.equiv (Pi.single i 1)) w = 1)
    (hj : C.scalar (D.equiv (Pi.single j 1)) w = 1) : i = j := by
  by_contra h
  let v : D.Fibre C i := ⟨w,hi⟩
  have he := v.scalar (Pi.single j 1)
  rw [Pi.single_eq_of_ne h, map_zero] at he
  exact one_ne_zero (hj.symm.trans he)

/-- The coefficient indices partition according to their multiplier idempotents. -/
def fibreEquiv : (Σ i, D.Fibre C i) ≃ C.unitary.W where
  toFun w := w.2.val
  invFun w := ⟨(D.exists_fibre C w).choose, w, (D.exists_fibre C w).choose_spec⟩
  left_inv := by
    rintro ⟨i,w,hw⟩
    dsimp only
    exact (show ∀ j (hj : C.scalar (D.equiv (Pi.single j 1)) w = 1),
      (⟨j,w,hj⟩ : Σ l, D.Fibre C l) = ⟨i,w,hw⟩ from fun j hj => by
        obtain rfl := D.unique_factor C hw hj
        rfl) _ _
  right_inv _ := rfl

instance nonempty_fibre (i : D.P.I) : Nonempty (D.Fibre C i) := by
  by_contra he
  have hz : C.scalar (D.equiv (Pi.single i 1)) = C.scalar (D.equiv 0) := by
    funext w
    obtain ⟨j,hj⟩ := D.exists_fibre C w
    have hji : j ≠ i := fun e => he ⟨w,e ▸ hj⟩
    let v : D.Fibre C j := ⟨w,hj⟩
    change C.scalar _ v.val = C.scalar _ v.val
    rw [v.scalar, v.scalar, Pi.single_eq_of_ne hji, Pi.zero_apply]
  have h := D.equiv.injective (C.scalar_closedEmbedding.injective hz)
  exact one_ne_zero (by simpa using congrFun h i : (1 : D.P.B i) = 0)

namespace Fibre

variable {D C} {i : D.P.I} (w : D.Fibre C i)

/-- Conjugation preserves the fibre because scalars are fixed. -/
def bar : D.Fibre C i := by
  refine ⟨C.unitary.bar w.val, (C.unitary.c w.val).injective ?_⟩
  rw [map_one]
  exact (congrFun (C.coefficientConjugation_scalar (D.equiv (Pi.single i 1))) w.val).trans w.property

theorem bar_involutive : Function.Involutive (bar (D := D) (C := C) (i := i)) :=
  fun v => Subtype.ext (C.unitary.bar_involutive v.val)

theorem conj_scalar (x : D.P.B i) :
    C.unitary.c w.val (w.bar.embedding.hom x) = w.embedding.hom x := by
  have h := congrFun (C.coefficientConjugation_scalar (D.equiv (Pi.single i x))) w.val
  change C.unitary.c w.val (C.scalar _ w.bar.val) = C.scalar _ w.val at h
  rwa [w.bar.scalar, w.scalar, Pi.single_eq_same] at h

/-- Each fibre is a single orbit under conjugation. -/
theorem eq_or_bar (v : D.Fibre C i) : v = w ∨ v = w.bar := by
  classical
  let x : C.M := fun j => if j = w.val ∨ j = C.unitary.bar w.val then 1 else 0
  have hx : C.unitary.coefficientConjugation x = x := by
    funext j
    have h : (C.unitary.bar j = w.val ∨ C.unitary.bar j = C.unitary.bar w.val) ↔
        (j = w.val ∨ j = C.unitary.bar w.val) := by
      rw [C.unitary.bar_involutive.injective.eq_iff, C.unitary.bar_involutive.eq_iff, or_comm]
    change C.unitary.c j (x (C.unitary.bar j)) = x j
    simp only [x,h,apply_ite, map_one,map_zero]
    split_ifs <;> rfl
  obtain ⟨s,hs⟩ := (C.fixedCoefficients x).mp hx
  obtain ⟨t,rfl⟩ := D.equiv.surjective s
  have ht : t i = 1 := by
    apply w.embedding.hom.injective
    rw [← w.scalar, hs, map_one]
    simp [x]
  have hv : x v.val = 1 := by rw [← hs, v.scalar, ht, map_one]
  by_contra! h
  have h₁ : v.val ≠ w.val := fun e => h.1 (Subtype.ext e)
  have h₂ : v.val ≠ C.unitary.bar w.val := fun e => h.2 (Subtype.ext e)
  simp [x,h₁,h₂] at hv

variable (x : ∀ v : D.Fibre C i, C.unitary.B v.val)

/-- Extend a tuple on the fibre by zero on every other multiplier factor. -/
def extend (j : C.unitary.W) : C.unitary.B j := by
  classical
  exact if h : C.scalar (D.equiv (Pi.single i 1)) j = 1 then x ⟨j,h⟩ else 0

theorem extend_val (v : D.Fibre C i) : extend x v.val = x v := by
  simp only [extend, dite_eq_left v.property]

theorem conj_involutive (v : D.Fibre C i) :
    C.unitary.c v.val (C.unitary.c v.bar.val (x v.bar.bar)) = x v := by
  have h := C.unitary.c_involutive (extend x) v.val
  change C.unitary.c v.val (C.unitary.c v.bar.val (extend x v.bar.bar.val)) = extend x v.val at h
  rwa [extend_val, extend_val] at h

theorem fixed (hx : ∀ v : D.Fibre C i, C.unitary.c v.val (x v.bar) = x v) :
    ∃ r : D.P.B i, ∀ v : D.Fibre C i, x v = v.embedding.hom r := by
  have he : C.unitary.coefficientConjugation (extend x) = extend x := by
    funext j
    by_cases hj : C.scalar (D.equiv (Pi.single i 1)) j = 1
    · let v : D.Fibre C i := ⟨j,hj⟩
      change C.unitary.c v.val (extend x v.bar.val) = extend x v.val
      rw [extend_val, extend_val, hx]
    · have hbj : C.scalar (D.equiv (Pi.single i 1)) (C.unitary.bar j) ≠ 1 := by
        intro h
        apply hj
        exact (congrFun (C.coefficientConjugation_scalar _) j).symm.trans
          ((congrArg (C.unitary.c j) h).trans (map_one _))
      change C.unitary.c j (extend x (C.unitary.bar j)) = extend x j
      simp only [extend, dite_eq_right hbj, dite_eq_right hj, map_zero]
  obtain ⟨s,hs⟩ := (C.fixedCoefficients (extend x)).mp he
  obtain ⟨t,rfl⟩ := D.equiv.surjective s
  refine ⟨t i,fun v => ?_⟩
  rw [← v.scalar, hs, extend_val]

end Fibre
end Langlands.BaseChange.Unitary.MultiplierPresentation
