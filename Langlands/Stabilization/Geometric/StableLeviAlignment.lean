import Langlands.Stabilization.Geometric.UnipotentFlagTransport

/-! # Stable coefficients on different presentations of a Levi label

Compare the invariant and proper inputs of the elliptic recursion at the
chosen coordinate. The proper input comparison descends in global rank.
-/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}

/-- The smaller coefficient families used by a given family, with the
elliptic support and extension by zero at inadmissible pairs. -/
structure CoefficientCase.LowerFamilies (A : CoefficientCase.{u,v,w,r} F) where
  elliptic : A.C.EllipticInputs
  C : ∀ e, CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis
  uses : ∀ e, A.Uses e (C e)

namespace StableLeviLabel

variable (D E : StableLeviLabel.{u,v,w,r} F S)

abbrev Ordinary := D.B.D.gamma D.δ.val.1
abbrev Pair := D.B.C.proper.Fibre D.δ.val.1

def invariantTerm (j : D.Ordinary) : ℂ :=
  D.B.C.invariant .elliptic D.δ.val.1 j * D.B.D.inverse ⟨D.δ.val.1,j⟩ D.δ.val

def properTerm (x : D.Pair) : ℂ :=
  D.B.C.weight x * D.B.C.lower .elliptic x.val.1 *
    Finsupp.single x.val.2 (1 : ℂ) D.δ.val.2

/-- Only the admissible stable pairs mapping to this coordinate can enter. -/
def Relevant (x : D.Pair) : Prop :=
  x.val.2 = D.δ.val.2 ∧ x.val.1 ∈ D.B.C.lowerEll ∧
    (D.B.C.proper.aux x.val.1.1).basis.admissibleΔE x.val.1.2.val

def child (L : D.B.LowerFamilies) (x : D.Pair) (hx : D.Relevant x) :
    StableLeviLabel.{u,v,w,r} F S where
  B := D.B.auxiliary x.val.1.1 (L.C x.val.1.1)
  places := D.places
  quasi := (D.B.C.proper.aux x.val.1.1).quasiSplit
  δ := x.val.1.2
  elliptic := (L.uses _ _).1.mp hx.2.1
  admissible := hx.2.2

theorem properTerm_eq (L : D.B.LowerFamilies) (x : D.Pair) (hx : D.Relevant x) :
    D.properTerm x = D.B.C.weight x * (D.child L x hx).coeff := by
  unfold properTerm
  rw [hx.1, Finsupp.single_eq_same, mul_one, (L.uses x.val.1.1 x.val.1.2).2.2,
    ite_eq_left hx.2.2]
  rfl

theorem properTerm_zero (h : D.B.C.EllipticInputs) (x : D.Pair) (hx : ¬ D.Relevant x) :
    D.properTerm x = 0 := by
  unfold properTerm
  by_cases hi : x.val.2 = D.δ.val.2
  · have hz : D.B.C.lower .elliptic x.val.1 = 0 := by
      by_contra hn
      exact hx ⟨hi, h.2 _ hn⟩
    rw [hz, mul_zero, zero_mul]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hi), mul_zero]

theorem coeff_eq (hrec : CoefficientRecursionStatement.{u,v,w,r}) :
    D.coeff = (∑ᶠ j, D.invariantTerm j) - ∑ᶠ x, D.properTerm x := by
  unfold coeff CoefficientFamilies.stable
  rw [(hrec D.B.C).2.2.2.1]
  congr 1
  · symm
    apply finsum_eq_sum_of_support_subset _ (s := (D.B.C.invariant .elliptic D.δ.val.1).support)
    exact fun i hi => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hi)
  · symm
    apply finsum_eq_sum_of_support_subset _ (s := (D.B.C.lowerFibre .elliptic D.δ.val.1).support)
    exact fun x hx => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hx))

/-- Reindex the ordinary coordinates and the proper fibres. Compatibility
on the smaller Levi labels is needed only over the selected coordinate. -/
structure Alignment (rel : StableLeviLabel.{u,v,w,r} F S → StableLeviLabel.{u,v,w,r} F S → Prop)
    where
  left : D.B.LowerFamilies
  right : E.B.LowerFamilies
  ordinary : D.Ordinary ≃ E.Ordinary
  invariant : ∀ i, D.B.C.invariant .elliptic D.δ.val.1 i =
    E.B.C.invariant .elliptic E.δ.val.1 (ordinary i)
  inverse : ∀ i, D.B.D.inverse ⟨D.δ.val.1,i⟩ D.δ.val =
    E.B.D.inverse ⟨E.δ.val.1,ordinary i⟩ E.δ.val
  pair : D.Pair ≃ E.Pair
  relevant : ∀ x, D.Relevant x ↔ E.Relevant (pair x)
  weight : ∀ x, D.Relevant x → D.B.C.weight x = E.B.C.weight (pair x)
  smaller : ∀ x (hx : D.Relevant x),
    rel (D.child left x hx) (E.child right (pair x) ((relevant x).mp hx))

variable {D E}

/-- Changes of presentation closed under the proper elliptic recursion. -/
structure Changes (F : Type u) [Field F] [NumberField F] (S : Finset (Place F)) where
  rel : StableLeviLabel.{u,v,w,r} F S → StableLeviLabel.{u,v,w,r} F S → Prop
  align : ∀ {D E}, rel D E → Nonempty (D.Alignment E rel)

theorem Changes.coeff_eq (M : Changes.{u,v,w,r} F S)
    (hrec : CoefficientRecursionStatement.{u,v,w,r}) (h : M.rel D E) : D.coeff = E.coeff := by
  suffices ∀ n, ∀ {X Y}, M.rel X Y → X.B.G.inductionRank < n → X.coeff = Y.coeff from
    this _ h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ hn => (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro X Y hXY hn
    obtain ⟨I⟩ := M.align hXY
    rw [X.coeff_eq hrec, Y.coeff_eq hrec]
    congr 1
    · apply finsum_eq_of_bijective I.ordinary I.ordinary.bijective
      intro i
      exact congrArg₂ (· * ·) (I.invariant i) (I.inverse i)
    · apply finsum_eq_of_bijective I.pair I.pair.bijective
      intro x
      by_cases hx : X.Relevant x
      · have hr := (hrec X.B.C).1 x.val.1.1
        have he := ih (I.smaller x hx) (lt_of_lt_of_le hr (Nat.le_of_lt_succ hn))
        rw [X.properTerm_eq I.left x hx, Y.properTerm_eq I.right _ ((I.relevant x).mp hx),
          I.weight x hx, he]
      · rw [X.properTerm_zero I.left.elliptic x hx,
          Y.properTerm_zero I.right.elliptic _ (mt (I.relevant x).mpr hx)]

end StableLeviLabel
end Langlands.Stabilization.Geometric
