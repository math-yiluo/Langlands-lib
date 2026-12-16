import Langlands.Endoscopy.Real.RealEllipticFourierStatement
import Langlands.Endoscopy.Real.CompactBinaryDualStatement

/-! # Dual Weil cohomology for the twisted compact elliptic torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil
open EllipticCohomology (Frequency frequency)

namespace EllipticWeil

variable {m : ℕ}

/-- The dual differential `1 - θ` is squaring on the inverted coordinate. -/
def differential (m : ℕ) : EllipticDual m →* EllipticDual m where
  toFun t i := Option.elim i (t none ^ 2) (fun _ => 1)
  map_one' := by funext i; cases i <;> simp
  map_mul' t u := by funext i; cases i <;> simp [mul_pow]

theorem differential_apply (t : EllipticDual m) :
    differential m t = t / ellipticReflection t := by
  funext i
  cases i <;> simp [differential, ellipticReflection, div_inv_eq_mul, sq]

theorem differential_action (w : RealWeil) (t : EllipticDual m) :
    differential m (ellipticAction m w t) = ellipticAction m w (differential m t) := by
  rw [ellipticAction_apply, ellipticAction_apply]
  split <;> simp

/-- The continuous discrepancy cocycle and the point in the dual torus. -/
def cycles (m : ℕ) : Subgroup ((RealWeil → EllipticDual m) × EllipticDual m) where
  carrier := {p | Continuous p.1 ∧ (∀ w v, p.1 (w * v) = p.1 w * ellipticAction m w (p.1 v)) ∧
    ∀ w, differential m (p.1 w) * p.2 = ellipticAction m w p.2}
  one_mem' := by exact ⟨continuous_const, by simp, by simp⟩
  mul_mem' := by
    intro p q hp hq
    refine ⟨hp.1.mul hq.1, ?_, ?_⟩
    · intro w v
      change p.1 (w * v) * q.1 (w * v) = p.1 w * q.1 w * ellipticAction m w (p.1 v * q.1 v)
      rw [hp.2.1, hq.2.1, map_mul, mul_mul_mul_comm]
    · intro w
      change differential m (p.1 w * q.1 w) * (p.2 * q.2) = ellipticAction m w (p.2 * q.2)
      rw [map_mul, mul_mul_mul_comm, hp.2.2, hq.2.2, map_mul]
  inv_mem' := by
    intro p hp
    refine ⟨hp.1.inv, ?_, ?_⟩
    · intro w v
      change (p.1 (w * v))⁻¹ = (p.1 w)⁻¹ * ellipticAction m w (p.1 v)⁻¹
      rw [hp.2.1, mul_inv, map_inv]
    · intro w
      change differential m (p.1 w)⁻¹ * p.2⁻¹ = ellipticAction m w p.2⁻¹
      rw [map_inv, ← mul_inv, hp.2.2, map_inv]

def boundary (m : ℕ) : EllipticDual m →* cycles m where
  toFun g := ⟨(fun w => ellipticAction m w g / g, differential m g), by
    refine ⟨?_, ?_, ?_⟩
    · have hc : Continuous (fun w => ellipticAction m w g) :=
        ((continuous_of_discreteTopology (f := fun b : Bool => if b then g⁻¹ else g)).comp
          continuous_parity).congr fun w => (ellipticAction_apply w g).symm
      exact hc.div' continuous_const
    · intro w v
      change ellipticAction m (w * v) g / g = ellipticAction m w g / g *
        ellipticAction m w (ellipticAction m v g / g)
      rw [map_mul, MulAut.mul_apply, map_div, mul_comm, div_mul_div_cancel]
    · intro w
      change differential m (ellipticAction m w g / g) * differential m g = _
      rw [map_div, div_mul_cancel, differential_action]⟩
  map_one' := Subtype.ext (Prod.ext (by funext w; simp) (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext (by funext w; simp [div_mul_div_comm]) (map_mul _ x y))

abbrev H1 (m : ℕ) := cycles m ⧸ (boundary m).range

def classOf (m : ℕ) : cycles m →* H1 m := QuotientGroup.mk' _

theorem classOf_eq (p q : cycles m) : classOf m p = classOf m q ↔ ∃ g, boundary m g = p / q :=
  QuotientGroup.eq_iff_div_mem

/-- Project a dual cycle onto the compact binary problem. -/
def last (p : cycles m) : CompactBinary.Dual.cycles :=
  ⟨(fun w => p.val.1 w none, p.val.2 none), by
    constructor
    · intro w v
      have h := congrFun (p.property.2.1 w v) none
      simp only [Pi.mul_apply, ellipticAction_apply] at h
      simp only [CompactBinary.Dual.act_apply]
      split <;> split at h <;> first | exact h | contradiction
    · intro w
      have h := congrFun (p.property.2.2 w) none
      simp only [Pi.mul_apply, ellipticAction_apply] at h
      simp only [CompactBinary.Dual.act_apply]
      split <;> split at h <;> first | exact h | contradiction⟩

theorem last_complex (p : cycles m) (z : ComplexWeil) : p.val.1 (ofComplex z) none = 1 :=
  CompactBinary.Dual.complex_trivial (last p) z

/-- Restrict the cocycle to one coordinate of the complex Weil subgroup. -/
def restriction (p : cycles m) (i : Half m) : ComplexWeil →ₜ* ℂˣ where
  toFun z := p.val.1 (ofComplex z) i
  map_one' := by
    have h := p.property.2.1 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    rw [map_one]
    exact congrFun (mul_left_cancel ((mul_one _).trans h)).symm i
  map_mul' z v := by rw [map_mul, p.property.2.1]; rfl
  continuous_toFun := (continuous_apply i).comp (p.property.1.comp ofComplex.continuous)

theorem restriction_weight (p : cycles m) (i : Half m) :
    ∃ k : ℤ, ∀ z : ComplexWeil, p.val.1 (ofComplex z) i = (z / star z) ^ k := by
  apply even_angular_weight (restriction p i)
  · change p.val.1 (ofComplex (-1)) i = 1
    rw [← j_sq, p.property.2.1]
    exact congrFun (mul_inv_cancel (p.val.1 j)) i
  · intro z
    have h := congrArg p.val.1 (j_mul_ofComplex z)
    rw [p.property.2.1, p.property.2.1] at h
    change p.val.1 j * (p.val.1 (ofComplex z))⁻¹ = p.val.1 (ofComplex (star z)) * p.val.1 j at h
    rw [mul_comm, mul_left_inj] at h
    exact congrFun h.symm i

/-- Normalization at `j` fixes the second coordinate up to signs. -/
theorem normalized_signs (p : cycles m) (hj : p.val.1 j = 1) :
    ∃! s, ellipticSigns m s = p.val.2 := by
  have hs := p.property.2.2 j
  rw [hj, map_one, one_mul] at hs
  change p.val.2 = p.val.2⁻¹ at hs
  exact (ellipticSigns_range _).mp hs.symm

/-- Normalize at `j` by an actual coboundary. -/
theorem normalize (p : cycles m) : ∃ q : cycles m, classOf m p = classOf m q ∧ q.val.1 j = 1 := by
  choose g hg using fun i => CompactBinary.complex_square (p.val.1 j i)
  refine ⟨p * boundary m g, ?_, ?_⟩
  · have h : classOf m (boundary m g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
    rw [map_mul, h]
    exact (mul_one (classOf m p)).symm
  · funext i
    change p.val.1 j i * ((g i)⁻¹ / g i) = 1
    rw [← hg i, ← mul_div_assoc, mul_inv_cancel_right, div_self']

/-- The fixed dual torus is exactly the image of the signs. -/
theorem fixed_iff (t : EllipticDual m) :
    (∀ w, ellipticAction m w t = t) ↔ t ∈ (ellipticSigns m).range := by
  constructor
  · intro h
    exact ((ellipticSigns_range t).mp (h j)).exists
  · rintro ⟨s, rfl⟩ w
    rw [ellipticAction_apply, ellipticSigns_inv, ite_self]

/-- Reduction by the identity component of the fixed dual torus changes no classes. -/
theorem fixed_component (m : ℕ) : connectedComponent (1 : (ellipticSigns m).range) = {1} := by
  have : Finite (ellipticSigns m).range := (Set.finite_range (ellipticSigns m)).to_subtype
  have : DiscreteTopology (ellipticSigns m).range :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ => isClosed_singleton
  exact connectedComponent_eq_singleton _

/-- A change of representative preserving the normalization is trivial. -/
theorem normalized_unique (p q : cycles m) (hp : p.val.1 j = 1) (hq : q.val.1 j = 1)
    (h : classOf m p = classOf m q) : p = q := by
  obtain ⟨g, hg⟩ := (classOf_eq p q).mp h
  have he := congrArg (fun x : cycles m => x.val.1 j) hg
  change g⁻¹ / g = p.val.1 j / q.val.1 j at he
  rw [hp, hq, div_one, div_eq_one] at he
  have hb : boundary m g = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · funext w
      change ellipticAction m w g / g = 1
      rw [ellipticAction_apply, he, ite_self, div_self']
    · change differential m g = 1
      rw [differential_apply]
      apply div_eq_one.mpr
      funext i
      cases i with
      | none => exact (congrFun he none).symm
      | some i => rfl
  exact div_eq_one.mp (hg.symm.trans hb)

/-- The continuous Weil cocycle of a frequency has trivial value at `j`. -/
def angular (n : Multiplicative (Fin m → ℤ)) (w : RealWeil) (i : Half m) : ℂˣ :=
  Option.elim i 1 (fun a => planeCharacter 1 w.complexPart ^ n.toAdd a)

theorem angular_mul (n : Multiplicative (Fin m → ℤ)) (w v : RealWeil) :
    angular n (w * v) = angular n w * ellipticAction m w (angular n v) := by
  have e := congrArg SemidirectProduct.left (map_mul (ellipticSection (fun _ : Half m => 1)) w v)
  funext i
  cases i with
  | none => rw [ellipticAction_apply]; split <;> simp [angular]
  | some a =>
    have h := congrFun e (some a)
    change planeCharacter 1 (w * v).complexPart = planeCharacter 1 w.complexPart *
      ellipticAction m w (fun _ => planeCharacter 1 v.complexPart) (some a) at h
    rw [ellipticAction_apply] at h ⊢
    cases hw : w.parity <;> simp [hw] at h <;> simp [angular, h, mul_zpow]

theorem angular_j (n : Multiplicative (Fin m → ℤ)) : angular n j = 1 := by
  funext i
  cases i with
  | none => rfl
  | some a =>
    change planeCharacter 1 1 ^ n.toAdd a = 1
    rw [map_one, one_zpow]

theorem angular_complex (n : Multiplicative (Fin m → ℤ)) (z : ComplexWeil) (i : Fin m) :
    angular n (ofComplex z) (some i) = (z / star z) ^ n.toAdd i := by
  change ((z / star z) ^ (1 : ℕ)) ^ n.toAdd i = _
  rw [pow_one]

/-- The sign in each coordinate and the angular cocycle on the fixed part. -/
def normal (m : ℕ) : Frequency m →* cycles m where
  toFun d := ⟨(angular d.2, ellipticSigns m d.1), by
    refine ⟨?_, angular_mul d.2, ?_⟩
    · apply continuous_pi
      rintro (_|i)
      · exact continuous_const (y := (1 : ℂˣ))
      · exact ((planeCharacter 1).continuous.comp continuous_complexPart).zpow (d.2.toAdd i)
    · intro w
      change differential m (angular d.2 w) * ellipticSigns m d.1 = ellipticAction m w (ellipticSigns m d.1)
      have h : differential m (angular d.2 w) = 1 := by
        funext i
        cases i <;> simp [differential, angular]
      rw [h, one_mul, ellipticAction_apply, ellipticSigns_inv, ite_self]⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext ?_ (map_one _)
    funext w i
    cases i <;> simp [angular]
  map_mul' d e := by
    apply Subtype.ext
    refine Prod.ext ?_ (map_mul _ d.1 e.1)
    funext w i
    cases i with
    | none => exact (one_mul _).symm
    | some i => exact zpow_add (planeCharacter 1 w.complexPart) (d.2.toAdd i) (e.2.toAdd i)

def normalClass (m : ℕ) : Frequency m →* H1 m := (classOf m).comp (normal m)

/-- On the inverted coordinate the normalization recovers the binary sign. -/
theorem last_sign (p : cycles m) :
    (CompactBinary.Dual.sign (CompactBinary.Dual.classOf (last p))).val =
      p.val.1 j none * p.val.2 none := rfl

theorem last_sign_normal (d : Frequency m) :
    (CompactBinary.Dual.sign (CompactBinary.Dual.classOf (last (normal m d)))).val =
      ellipticSigns m d.1 none := by
  rw [last_sign]
  change angular d.2 j none * ellipticSigns m d.1 none = _
  rw [angular_j, Pi.one_apply, one_mul]

/-- The cocycle of the frequency attached to a nonnegative weight agrees with the
actual torus Weil section, provided the last weight is zero. -/
theorem normal_section (s : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) (w : RealWeil) :
    (normal m (frequency s b)).val.1 w = (ellipticSection b w).left := by
  funext i
  cases i with
  | none =>
    change 1 = (w.complexPart / star w.complexPart) ^ b none
    rw [hb, pow_zero]
  | some i =>
    change ((w.complexPart / star w.complexPart) ^ (1 : ℕ)) ^ (b (some i) : ℤ) =
      (w.complexPart / star w.complexPart) ^ b (some i)
    rw [pow_one, zpow_natCast]

/-- The sign stays fixed when the parameter cocycle is inverted. -/
theorem normal_inverse (s : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) :
    (normal m (frequency s b)⁻¹).val =
      (fun w => (ellipticSection b w).left⁻¹, ellipticSigns m s) := by
  rw [map_inv]
  apply Prod.ext
  · funext w
    exact congrArg Inv.inv (normal_section s b hb w)
  · exact ellipticSigns_inv s

end EllipticWeil

/-- The dual cohomology of the twisted torus is classified by signs and fixed weights. -/
def RealEllipticDualStatement : Prop :=
  ∀ m : ℕ, Function.Bijective (EllipticWeil.normalClass m)

end Langlands.Endoscopy.Real
