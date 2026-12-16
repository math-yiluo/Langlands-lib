import Langlands.Endoscopy.Real.CompactBinaryPacketStatement

/-! # Real twisted cohomology for a product of norm-one tori -/

noncomputable section

namespace Langlands.Endoscopy.Real

namespace EllipticCohomology

open EvenOrthogonal

/-- Complex points of the compact real torus, ordered with the inverted coordinate last. -/
abbrev Points (m : ℕ) := Half m → ℂˣ

variable {m : ℕ}

/-- Real structure on complex points. -/
def sigma (m : ℕ) : Points m →* Points m where
  toFun t i := (star (t i))⁻¹
  map_one' := by funext i; simp
  map_mul' x y := by funext i; simp [mul_comm]

/-- The diagram involution fixes the first `m` coordinates. -/
def theta (m : ℕ) : Points m →* Points m where
  toFun := ellipticReflection
  map_one' := by funext i; cases i <;> simp [ellipticReflection]
  map_mul' x y := by funext i; cases i <;> simp [ellipticReflection, mul_comm]

theorem sigma_sigma (t : Points m) : sigma m (sigma m t) = t := by
  funext i
  change (star (star (t i))⁻¹)⁻¹ = t i
  simp

theorem theta_sigma (t : Points m) : theta m (sigma m t) = sigma m (theta m t) := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    change ((star (t none))⁻¹)⁻¹ = (star (t none)⁻¹)⁻¹
    rw [star_inv]

/-- Write a pair as `(z(σ), δ)` in the convention before inversion of the cocycle. -/
def cycles (m : ℕ) : Subgroup (Points m × Points m) where
  carrier := {p | p.1 * sigma m p.1 = 1 ∧ theta m p.1 * p.2 = p.1 * sigma m p.2}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨x, t⟩ ⟨y, u⟩ ⟨hx, ht⟩ ⟨hy, hu⟩
    change x * sigma m x = 1 at hx
    change y * sigma m y = 1 at hy
    change theta m x * t = x * sigma m t at ht
    change theta m y * u = y * sigma m u at hu
    change x * y * sigma m (x * y) = 1 ∧ theta m (x * y) * (t * u) = x * y * sigma m (t * u)
    simp only [map_mul]
    exact ⟨by rw [mul_mul_mul_comm, hx, hy, one_mul],
      by rw [mul_mul_mul_comm, ht, hu, mul_mul_mul_comm]⟩
  inv_mem' := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change x * sigma m x = 1 at hx
    change theta m x * t = x * sigma m t at ht
    change x⁻¹ * sigma m x⁻¹ = 1 ∧ theta m x⁻¹ * t⁻¹ = x⁻¹ * sigma m t⁻¹
    simp only [map_inv, ← mul_inv, hx, ht, inv_one, and_self]

/-- Change of representative by twisted conjugation over the complex numbers. -/
def boundary (m : ℕ) : Points m →* cycles m where
  toFun g := ⟨(g / sigma m g, g / theta m g), by
    change g / sigma m g * sigma m (g / sigma m g) = 1 ∧
      theta m (g / sigma m g) * (g / theta m g) = g / sigma m g * sigma m (g / theta m g)
    simp only [map_div, sigma_sigma, theta_sigma]
    constructor
    · rw [div_mul_div_cancel, div_self']
    · rw [mul_comm, div_mul_div_cancel, div_mul_div_cancel]⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (by simp [div_mul_div_comm]) (by simp [div_mul_div_comm]))

abbrev H1 (m : ℕ) := cycles m ⧸ (boundary m).range

def classOf (m : ℕ) : cycles m →* H1 m := QuotientGroup.mk' _

theorem classOf_eq_one (p : cycles m) : classOf m p = 1 ↔ ∃ g, boundary m g = p :=
  QuotientGroup.eq_one_iff p

theorem classOf_eq (p q : cycles m) : classOf m p = classOf m q ↔ ∃ g, boundary m g = p / q := by
  exact QuotientGroup.eq_iff_div_mem

/-- A real point in complex coordinates. -/
def includeCircle (m : ℕ) : CompactElliptic m →* Points m where
  toFun t i := Circle.toUnits (t i)
  map_one' := by funext i; exact map_one Circle.toUnits
  map_mul' t u := by funext i; exact map_mul Circle.toUnits _ _

theorem sigma_includeCircle (t : CompactElliptic m) : sigma m (includeCircle m t) = includeCircle m t := by
  funext i
  have h : star (Circle.toUnits (t i)) = (Circle.toUnits (t i))⁻¹ := by
    apply Units.ext
    rw [Units.coe_star]
    exact (Circle.coe_inv_eq_conj (t i)).symm
  exact (congrArg Inv.inv h).trans (inv_inv _)

theorem sigma_signs (s : PairSigns m) : sigma m (ellipticSigns m s) = ellipticSigns m s := by
  refine Eq.trans ?_ (ellipticSigns_inv s)
  funext i
  change (star (ellipticSigns m s i))⁻¹ = (ellipticSigns m s i)⁻¹
  apply congrArg Inv.inv
  apply Units.ext
  rw [Units.coe_star]
  change star (((s i) : ℤ) : ℂ) = (((s i) : ℤ) : ℂ)
  simp

theorem theta_signs (s : PairSigns m) : theta m (ellipticSigns m s) = ellipticSigns m s := by
  funext i
  cases i with
  | some i => rfl
  | none => exact congrFun (ellipticSigns_inv s) none

/-- Pairs consisting of a sign cocycle and a real point. -/
def representative (m : ℕ) : PairSigns m × CompactElliptic m →* cycles m where
  toFun p := ⟨(ellipticSigns m p.1, includeCircle m p.2), by
    change ellipticSigns m p.1 * sigma m (ellipticSigns m p.1) = 1 ∧
      theta m (ellipticSigns m p.1) * includeCircle m p.2 =
        ellipticSigns m p.1 * sigma m (includeCircle m p.2)
    rw [sigma_signs, theta_signs, sigma_includeCircle]
    exact ⟨by simpa only [ellipticSigns_inv] using inv_mul_cancel (ellipticSigns m p.1), rfl⟩⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (by simp) (by simp))

/-- Set the last angular coordinate equal to one. -/
def pad (m : ℕ) : (Fin m → Circle) →* CompactElliptic m where
  toFun t i := Option.elim i 1 t
  map_one' := by funext i; cases i <;> rfl
  map_mul' _ _ := by funext i; cases i <;> simp

/-- The map from signs and the remaining circle coordinates to twisted cohomology. -/
def comparison (m : ℕ) : PairSigns m × (Fin m → Circle) →* H1 m :=
  (classOf m).comp ((representative m).comp ((MonoidHom.id _).prodMap (pad m)))

/-- A real point on the inverted coordinate can be removed by a real change of representative. -/
theorem class_representative (s : PairSigns m) (t : CompactElliptic m) :
    classOf m (representative m (s, t)) = comparison m (s, fun i => t (some i)) := by
  let u := pad m (fun i => t (some i))
  change classOf m _ = classOf m (representative m (s, u))
  obtain ⟨w, hw⟩ := CompactBinary.circle_square_surjective (t none)
  change w ^ 2 = t none at hw
  let a : CompactElliptic m := fun i => Option.elim i w (fun _ => 1)
  refine (classOf_eq _ _).mpr ⟨includeCircle m a, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change includeCircle m a / sigma m (includeCircle m a) = ellipticSigns m s / ellipticSigns m s
    rw [sigma_includeCircle, div_self', div_self']
  · change includeCircle m a / theta m (includeCircle m a) = includeCircle m t / includeCircle m u
    funext i
    cases i with
    | some i =>
      change Circle.toUnits 1 / Circle.toUnits 1 = Circle.toUnits (t (some i)) / Circle.toUnits (t (some i))
      rw [div_self', div_self']
    | none =>
      change Circle.toUnits w / (Circle.toUnits w)⁻¹ = Circle.toUnits (t none) / Circle.toUnits 1
      rw [div_inv_eq_mul, ← sq, ← map_pow, hw, map_one, div_one]

/-- The geometric invariant of a point with trivial pure twist. -/
def geometric (m : ℕ) : CompactElliptic m →* H1 m :=
  (classOf m).comp ((representative m).comp ((1 : CompactElliptic m →* PairSigns m).prod
    (MonoidHom.id _)))

theorem geometric_apply (t : CompactElliptic m) :
    geometric m t = comparison m (1, fun i => t (some i)) :=
  class_representative 1 t

/-- Equality of the untwisted coordinates is exactly twisted conjugacy of real points. -/
theorem fixed_iff_conjugate (t u : CompactElliptic m) :
    (∀ i, t (some i) = u (some i)) ↔ ∃ x, x⁻¹ * t * compactReflection m x = u := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := CompactBinary.circle_square_surjective (u none / t none)
    change w ^ 2 = u none / t none at hw
    refine ⟨fun i => Option.elim i w⁻¹ (fun _ => 1), ?_⟩
    funext i
    cases i with
    | some i =>
      change (1 : Circle)⁻¹ * t (some i) * 1 = _
      rw [inv_one, one_mul, mul_one, h]
    | none =>
      change (w⁻¹)⁻¹ * t none * (w⁻¹)⁻¹ = _
      rw [inv_inv, mul_right_comm, ← sq, hw, div_mul_cancel]
  · rintro ⟨x, rfl⟩ i
    change t (some i) = (x (some i))⁻¹ * t (some i) * x (some i)
    rw [mul_right_comm, inv_mul_cancel, one_mul]

theorem geometric_eq_iff (t u : CompactElliptic m) :
    geometric m t = geometric m u ↔ ∃ x, x⁻¹ * t * compactReflection m x = u := by
  rw [← fixed_iff_conjugate]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (classOf_eq (representative m (1, t)) (representative m (1, u))).mp h
    intro i
    have he := congrArg (fun p : cycles m => p.val.2 (some i)) hg
    change g (some i) / g (some i) = Circle.toUnits (t (some i)) / Circle.toUnits (u (some i)) at he
    rw [div_self', eq_comm, div_eq_one] at he
    exact Circle.ext (congrArg Units.val he)
  · intro h
    rw [geometric_apply, geometric_apply, funext h]

theorem geometric_binary (t : CompactElliptic 0) : geometric 0 t = 1 := by
  rw [geometric_apply, show (fun i => t (some i)) = (1 : Fin 0 → Circle) from
    funext fun i => Fin.elim0 i]
  exact map_one (comparison 0)

/-- In the binary case the invariant contributes one to every multiplicative pairing. -/
theorem pair_binary {A : Type*} [Monoid A] (L : H1 0 →* A) (t : CompactElliptic 0) :
    L (geometric 0 t) = 1 := by rw [geometric_binary, map_one]

end EllipticCohomology

open EllipticCohomology

/-- Twisted cohomology consists of one sign per circle and one circle per fixed coordinate. -/
def RealEllipticCohomologyStatement : Prop :=
  ∀ m : ℕ, Function.Bijective (comparison m)

end Langlands.Endoscopy.Real
