import Langlands.Stabilization.Geometric.UnipotentRelativeFactors

/-! # Comparison of relative factors through intermediate regular rows -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open TransferRow

variable {F : Type} [Field F] [NumberField F] {A B C D E H : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {e : E.Source} {h : H.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {Q : PlaceMatching e h}
    {V : Finset (Place F)} {v : Place F}
    {z : (N.locus v).regular} {q : (M.locus v).regular} {w : (Q.locus v).regular}

namespace TransferRow.OrbitMap

/-- Compose lifts, using coverage only up to conjugacy at the intermediate row. -/
def trans (I : OrbitMap N M v z q) (J : OrbitMap M Q v q w) : OrbitMap N Q v z w where
  lift p hp := J.lift (I.lift p hp) (I.image p hp)
  image p hp := J.image _ (I.image p hp)
  classes p hp s hs := (J.classes _ _ _ _).trans (I.classes p hp s hs)
  covers x hx := by
    obtain ⟨y,hy,he⟩ := J.covers x hx
    obtain ⟨p,hp,hp'⟩ := I.covers y hy
    exact ⟨p,hp,((J.classes _ (I.image p hp) _ hy).mpr hp').trans he⟩

end TransferRow.OrbitMap

namespace Reference

/-- The base-point correction between two systems of factors. -/
structure Adjustment (l : Reference N V) (r : Reference M V) where
  χ : Place F → ℂˣ
  product : (∏ v ∈ V, χ v) = (l.pairing * l.outside) / (r.pairing * r.outside)

variable {l : Reference N V} {r : Reference M V} {s : Reference Q V}

theorem invariant (l : Reference N V) (z : (N.locus v).regular) {p p' : (C v).Index}
    (hp : (N.locus v).image z.val p) (hp' : (N.locus v).image z.val p')
    (he : LocalTestData.Conjugate p p') : l.relative v z p hp = l.relative v z p' hp' := by
  apply Units.ext
  apply mul_right_cancel₀ (l.base v).ne_zero
  rw [← l.compare,← l.compare]
  exact (N.factors v).invariant z p p' he

namespace Adjustment

/-- When the global pairings and canonical products agree, no adjustment
is needed in the relative comparison. -/
def trivial (hp : l.pairing = r.pairing) (hc : l.outside = r.outside) : Adjustment l r where
  χ _ := 1
  product := by simp [hp,hc]

def ofBase (l : Reference N V) (r : Reference M V) : Adjustment l r where
  χ v := r.base v / l.base v
  product := by rw [Finset.prod_div_distrib,r.product,l.product,inv_div_inv]

def trans (u : Adjustment l r) (t : Adjustment r s) : Adjustment l s where
  χ v := u.χ v * t.χ v
  product := by rw [Finset.prod_mul_distrib,u.product,t.product,div_mul_div_cancel]

def symm (u : Adjustment l r) : Adjustment r l where
  χ v := (u.χ v)⁻¹
  product := by rw [Finset.prod_inv_distrib,u.product,inv_div]

/-- The test multiplier times the relative factor on the smaller group
is the corrected relative factor on the ambient group. -/
def Along (u : Adjustment l r) (I : OrbitMap N M v z q) (t : ℂ) : Prop :=
  ∀ p hp, t * (l.relative v z p hp : ℂ) = (u.χ v : ℂ) *
    (r.relative v q (I.lift p hp) (I.image p hp) : ℂ)

variable {u : Adjustment l r} {I : OrbitMap N M v z q} {t : ℂ}

theorem Along.trans {u' : Adjustment r s} {J : OrbitMap M Q v q w} {t' : ℂ}
    (hi : u.Along I t) (hj : u'.Along J t') : (u.trans u').Along (I.trans J) (t * t') := by
  intro p hp
  dsimp only [Adjustment.trans,OrbitMap.trans,Units.val_mul]
  rw [mul_right_comm t t',hi p hp,mul_assoc,mul_comm _ t',hj _ (I.image p hp),mul_assoc]

/-- A ratio of the bases converts an absolute local comparison into a
relative one, including when the matching set is empty. -/
theorem along_of_absolute (l : Reference N V) (r : Reference M V)
    (I : OrbitMap N M v z q) (t : ℂ)
    (he : ∀ p hp, t * (N.factors v).Δ z p = (M.factors v).Δ q (I.lift p hp)) :
    (ofBase l r).Along I t := by
  intro p hp
  apply mul_right_cancel₀ (l.base v).ne_zero
  simp only [ofBase,Units.val_div_eq_div_val]
  rw [mul_assoc,← l.compare,he p hp,r.compare _ _ _ (I.image p hp),
    mul_right_comm _ _ (l.base v : ℂ),div_mul_cancel₀ _ (l.base v).ne_zero,mul_comm]

theorem Along.congr {I' : OrbitMap N M v z q} (hi : u.Along I t)
    (he : ∀ p hp, LocalTestData.Conjugate (I.lift p hp) (I'.lift p hp)) : u.Along I' t := by
  intro p hp
  rw [hi p hp,r.invariant q (I.image p hp) (I'.image p hp) (he p hp)]

theorem Along.reverse {I' : OrbitMap M N v q z} (hi : u.Along I t) (ht : t ≠ 0)
    (he : ∀ p hp, LocalTestData.Conjugate (I.lift (I'.lift p hp) (I'.image p hp)) p) :
    u.symm.Along I' t⁻¹ := by
  intro p hp
  have hf := hi _ (I'.image p hp)
  rw [r.invariant q _ hp (he p hp)] at hf
  simp only [Adjustment.symm,Units.val_inv_eq_inv_val]
  apply mul_left_cancel₀ ht
  rw [mul_inv_cancel_left₀ ht, mul_left_comm, hf,inv_mul_cancel_left₀ (u.χ v).ne_zero]

/-- On a pair of matching indices the common ambient relative factor cancels. -/
theorem Along.pair {u' : Adjustment s r} {J : OrbitMap Q M v w q} {t' : ℂ}
    (hi : u.Along I t) (hj : u'.Along J t') {p : (C v).Index} {p' : (E v).Index}
    (hp : (N.locus v).image z.val p) (hp' : (Q.locus v).image w.val p')
    (he : LocalTestData.Conjugate (I.lift p hp) (J.lift p' hp')) :
    t * (l.relative v z p hp : ℂ) = t' * (s.relative v w p' hp' : ℂ) *
      ((u.trans u'.symm).χ v : ℂ) := by
  rw [hi p hp,hj p' hp',r.invariant q (I.image p hp) (J.image p' hp') he]
  simp only [Adjustment.trans,symm,Units.val_mul,Units.val_inv_eq_inv_val]
  rw [mul_comm (u'.χ v : ℂ),mul_assoc,mul_left_comm (u'.χ v : ℂ) (u.χ v : ℂ),
    mul_inv_cancel₀ (u'.χ v).ne_zero,mul_one,mul_comm]

end Adjustment
end Reference
end Langlands.Stabilization.Geometric.RegularOrbit
