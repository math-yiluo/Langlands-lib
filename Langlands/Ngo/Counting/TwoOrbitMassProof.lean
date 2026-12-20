import Langlands.Ngo.Counting.TwoOrbitMass
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Computing the weighted count for two twisted orbits -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v w t

/-- Sum over two distinct representatives, transporting finiteness of endomorphisms
from them to all objects by conjugation. -/
private theorem massOfTwoClasses {C : Type*} [Groupoid C] (x y : C)
    (sep : IsEmpty (x ⟶ y)) (cover : ∀ z : C, Nonempty (x ≅ z) ∨ Nonempty (y ≅ z))
    (hx : Finite (x ⟶ x)) (hy : Finite (y ⟶ y)) :
    ∃ h : IsFinite C, ∀ (K : Type w) [Field K] (a : Weight C K),
      weightedCard h a = a.val x / (Nat.card (x ⟶ x) : K) +
        a.val y / (Nat.card (y ⟶ y) : K) := by
  let rep : Bool → C := fun b => if b then x else y
  have ne : toSkeleton x ≠ toSkeleton y := fun e => sep.false (Skeleton.isoOfEq e).hom
  have bij : Function.Bijective fun i => toSkeleton (rep i) := by
    constructor
    · intro i j h
      cases i <;> cases j
      · rfl
      · exact (ne h.symm).elim
      · exact (ne h).elim
      · rfl
    · intro s
      rcases cover ((fromSkeleton C).obj s) with h | h
      · exact ⟨true, toSkeleton_eq_iff.mpr h⟩
      · exact ⟨false, toSkeleton_eq_iff.mpr h⟩
  have finiteEnd (z : C) : Finite (z ⟶ z) := by
    rcases cover z with e | e <;> exact Finite.of_equiv _ (e.some.homCongr e.some)
  refine ⟨⟨inferInstance, Finite.of_surjective _ bij.surjective, finiteEnd⟩, ?_⟩
  intro K _ a
  rw [weightedCard_eq_sum _ _ rep bij, Fintype.sum_bool]
  rfl

/-- The twisted groupoid of the two parametrized orbits in Ngô 8.1.15 has one
class above each orbit, with stabilizers of orders one and `Nat.card (FixedKernel c σ)`. -/
theorem twoOrbitMass : TwoOrbitMassStatement.{u, v, w, t} := by
  intro P _ M _ σ τ he B _ c r z H lang hfin s d hs hd
  have injR : Function.Injective r := fun a b h =>
    Sum.inl.inj (H.partition.injective
      (show Sum.elim r z (.inl a) = Sum.elim r z (.inl b) from h))
  have injZ : Function.Injective z := fun a b h =>
    Sum.inr.inj (H.partition.injective
      (show Sum.elim r z (.inr a) = Sum.elim r z (.inr b) from h))
  have disjoint (g : P) (i : B) : r g ≠ z i := fun h =>
    Sum.inl_ne_inr (H.partition.injective
      (show Sum.elim r z (.inl g) = Sum.elim r z (.inr i) from h))
  have actR (g : P) : g • r 1 = r g := by rw [H.regular, mul_one]
  have actZ (g : P) : g • z 1 = z (c g) := by rw [H.quotient, mul_one]

  obtain ⟨q, hq⟩ := H.onto d⁻¹
  let x : TwistedGroupoid σ τ he := ActionCategory.objEquiv P _
    ⟨r 1, s⁻¹, by rw [hs, H.regular, inv_mul_cancel]⟩
  let y : TwistedGroupoid σ τ he := ActionCategory.objEquiv P _
    ⟨z 1, q, by rw [hd, H.quotient, hq, inv_mul_cancel]⟩
  have sep : IsEmpty (x ⟶ y) := by
    refine ⟨fun f => disjoint f.hom 1 ?_⟩
    rw [← actR]
    exact congrArg TwistedPoint.point (show (f.hom : P) • x.back = y.back from f.map_val)

  have cover (w : TwistedGroupoid σ τ he) : Nonempty (x ≅ w) ∨ Nonempty (y ≅ w) := by
    obtain ⟨g | i, hm⟩ := H.partition.surjective w.back.point
    · -- Translate back to the regular origin, where the twist is forced.
      let t := g⁻¹ • w.back
      have ht : t.point = r 1 := (eq_inv_smul_iff.mpr ((actR g).trans hm)).symm
      have hfix := t.fixed
      rw [ht, hs, H.regular] at hfix
      have heq : x.back = t := TwistedPoint.ext ht.symm
        (eq_inv_iff_mul_eq_one.mpr (injR hfix)).symm
      have hg : g • x.back = w.back := eq_inv_smul_iff.mp heq
      exact Or.inl ⟨asIso (show x ⟶ w from Functor.Elements.homMk g hg)⟩
    · -- At the quotient origin only the image of the twist is forced.
      obtain ⟨g, hg⟩ := H.onto i
      let t := g⁻¹ • w.back
      have ht : t.point = z 1 := by
        apply Eq.symm
        apply eq_inv_smul_iff.mpr
        rw [actZ, hg]
        exact hm
      have hfix := t.fixed
      rw [ht, hd, H.quotient] at hfix
      have hc : c t.twist = d⁻¹ := eq_inv_iff_mul_eq_one.mpr (injZ hfix)
      obtain ⟨a, ha, hLang⟩ := lang (t.twist * q⁻¹) (by
        rw [map_mul, map_inv, hc, hq, mul_inv_cancel])
      have heq : a • y.back = t := by
        apply TwistedPoint.ext
        · change a • z 1 = t.point
          rw [actZ, ha, ht]
        · change a * q * (σ a)⁻¹ = t.twist
          rw [mul_right_comm, hLang, inv_mul_cancel_right]
      have hga : (g * a) • y.back = w.back := by
        rw [mul_smul, heq]
        exact smul_inv_smul g w.back
      exact Or.inr ⟨asIso (show y ⟶ w from Functor.Elements.homMk (g * a) hga)⟩

  have cardX : Nat.card (x ⟶ x) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨𝟙 x, fun f => ?_⟩
    have hp : (f.hom : P) • r 1 = r 1 :=
      congrArg TwistedPoint.point (show (f.hom : P) • x.back = x.back from f.map_val)
    rw [actR] at hp
    exact Functor.Elements.hom_ext (injR hp)
  have fixes (a : P) : a • y.back = y.back ↔ c a = 1 ∧ σ a = a := by
    constructor
    · intro e
      have hp : a • z 1 = z 1 := congrArg TwistedPoint.point e
      have ht : a * q * (σ a)⁻¹ = q := congrArg TwistedPoint.twist e
      rw [actZ] at hp
      rw [mul_inv_eq_iff_eq_mul, mul_comm a, mul_right_inj] at ht
      exact ⟨injZ hp, ht.symm⟩
    · rintro ⟨ha, hσ⟩
      apply TwistedPoint.ext
      · change a • z 1 = z 1
        rw [actZ, ha]
      · change a * q * (σ a)⁻¹ = q
        rw [hσ, mul_comm a, mul_inv_cancel_right]
  let e : (y ⟶ y) ≃ FixedKernel c σ :=
    ((ActionCategory.stabilizerIsoEnd P y.back).toEquiv.trans End.homEquiv).symm.trans
      (Equiv.subtypeEquivRight fixes)
  have fx : Finite (x ⟶ x) := Nat.finite_of_card_ne_zero (cardX.trans_ne one_ne_zero)
  have fy : Finite (y ⟶ y) := Finite.of_equiv _ e.symm
  obtain ⟨h, mass⟩ := massOfTwoClasses.{w} x y sep cover fx fy
  refine ⟨h, x, y, rfl, rfl, rfl, hq, sep, cover, cardX, Nat.card_congr e, ?_⟩
  intro K _ _ a
  rw [mass K a, cardX, Nat.card_congr e, Nat.cast_one, div_one]

end Langlands.Ngo.Counting
