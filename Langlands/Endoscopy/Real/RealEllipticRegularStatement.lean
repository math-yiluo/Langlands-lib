import Langlands.Endoscopy.Real.RealEllipticTwistedInvariantStatement

/-! # The special orthogonal centralizer of a twisted elliptic element -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m}

/-- The eigenvalues on the fixed pairs and on the two lines of the exchanged pair. -/
def eigenvalues (a : Points m) : Index m → ℂ
  | .inl (some i) => (a (some i)).val
  | .inr (some i) => ((a (some i))⁻¹).val
  | .inl none => 1
  | .inr none => -1

/-- The eigenvalue multiplicities are independent of the last torus coordinate. -/
theorem eigenvalues_congr {a b : Points m} (h : ∀ i, a (some i) = b (some i)) :
    eigenvalues a = eigenvalues b := by
  funext i
  rcases i with (_ | _) | (_ | _) <;> simp [eigenvalues, h]

def eigenBasis (a : Points m) : Pairs m ≃ₗ[ℂ] Space m ℂ where
  toFun x i := match i with
    | .inl (some j) => (x (some j)).1
    | .inr (some j) => (x (some j)).2
    | .inl none => (x none).1 + (a none).val * (x none).2
    | .inr none => (x none).1 - (a none).val * (x none).2
  invFun x i := match i with
    | some j => (x (.inl (some j)), x (.inr (some j)))
    | none => ((x (.inl none) + x (.inr none)) / 2,
        ((a none)⁻¹).val * ((x (.inl none) - x (.inr none)) / 2))
  left_inv x := by
    funext i
    cases i with
    | some i => rfl
    | none =>
      apply Prod.ext
      · dsimp; ring
      · dsimp
        rw [show ((x none).1 + (a none).val * (x none).2 -
          ((x none).1 - (a none).val * (x none).2)) / 2 = (a none).val * (x none).2 by ring,
          ← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> dsimp <;> simp only [← mul_assoc, Units.mul_inv, one_mul] <;> ring
  map_add' x y := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> simp <;> ring
  map_smul' c x := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> simp <;> ring

namespace ComplexChart

variable {e : Chart d s} (E : ComplexChart e)

theorem twisted_eigenvalues (a : Points m) (x : Space m ℂ) (i : Index m) :
    eigenBasis a (E.coord ((E.twisted a).val x)) i =
      eigenvalues a i * eigenBasis a (E.coord x) i := by
  change eigenBasis a (E.coord ((E.rotate a).val (E.mirror.val x))) i = _
  rw [rotate_apply, mirror_apply]
  rcases i with (_ | _) | (_ | _) <;>
    simp [eigenBasis, scale, lastSwap, pairScale, eigenvalues]
  ring

theorem det_mirror : det m (complexUnit d) E.mirror = -1 := by
  let B := E.coord.trans (torusPairs m).symm
  have he : B * E.mirror.val = (epsilon m (1 : ℂˣ)).val * B := by
    apply LinearEquiv.ext
    intro x
    change (torusPairs m).symm (E.coord (E.mirror.val x)) =
      reflect m ℂ ((torusPairs m).symm (E.coord x))
    rw [mirror_apply]
    funext i
    rcases i with (_ | _) | (_ | _) <;> simp [torusPairs, lastSwap, reflect] <;> ring
  have hd := congrArg LinearEquiv.det he
  rw [map_mul, map_mul, mul_comm (LinearEquiv.det (epsilon m (1 : ℂˣ)).val), mul_right_inj] at hd
  exact hd.trans (det_epsilon m (1 : ℂˣ))

theorem det_twisted (a : Points m) : det m (complexUnit d) (E.twisted a) = -1 := by
  rw [twisted, map_mul, det_mirror, show det m _ (E.rotate a) = 1 from E.rotate_special a, one_mul]

theorem det_realizes {δ : full m d} {u : CompactElliptic m} (hu : E.Realizes δ u) :
    det m d δ = -1 := by
  have he : matrix (E.twisted (includeCircle m u)) = (matrix δ).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [matrix, Matrix.map_apply, matrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have hj : (Pi.single j 1 : Space m ℂ) = realVector (Pi.single j 1) := by
      funext k
      by_cases hk : k = j <;> simp [realVector, hk]
    rw [hj]
    exact congrFun (hu (Pi.single j 1)) i
  have hd : (algebraMap ℝ ℂ) (matrix δ).det = (matrix (E.twisted (includeCircle m u))).det := by
    rw [he]
    exact (algebraMap ℝ ℂ).map_det _
  rw [matrix_det, matrix_det, det_twisted] at hd
  apply Units.ext
  apply Complex.ofReal_injective
  simpa using hd

theorem theta_fixed (b : Points m) : theta m b = b ↔ b none = 1 ∨ b none = -1 := by
  have hf : theta m b = b ↔ (b none)⁻¹ = b none := by
    refine ⟨fun h => congrFun h none, fun h => funext fun i => ?_⟩
    cases i with
    | some i => rfl
    | none => exact h
  rw [hf]
  constructor
  · intro hi
    have hh : (b none).val ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, show b none * b none = 1 by simpa only [hi] using inv_mul_cancel (b none)]
      rfl
    exact (sq_eq_one_iff.mp hh).imp Units.ext Units.ext
  · rintro (h | h) <;> simp [h]

theorem rotate_commute (a b : Points m) :
    Commute (E.rotate b) (E.twisted a) ↔ theta m b = b := by
  change E.rotate b * (E.rotate a * E.mirror) = E.rotate a * E.mirror * E.rotate b ↔ _
  rw [mul_assoc (E.rotate a), mirror_rotate, ← mul_assoc, ← mul_assoc,
    mul_left_inj, ← map_mul, ← map_mul, E.rotate_injective.eq_iff, mul_comm b, mul_right_inj, eq_comm]

/-- Abelian fixed subgroup on complex points of the special orthogonal group. -/
def AbelianFixed (a : Points m) : Prop :=
  ∀ g h : special m (complexUnit d), Commute g.val (E.twisted a) →
    Commute h.val (E.twisted a) → Commute g h

/-- The special centralizer consists exactly of the rotations fixed by the involution. -/
def HasFixedCentralizer (a : Points m) : Prop :=
  ∀ g : special m (complexUnit d), Commute g.val (E.twisted a) ↔
    ∃ b : Points m, theta m b = b ∧ E.rotate b = g.val

theorem abelian_of_fixed {a : Points m} (h : E.HasFixedCentralizer a) : E.AbelianFixed a := by
  intro g k hg hk
  obtain ⟨b, _, hb⟩ := (h g).mp hg
  obtain ⟨c, _, hc⟩ := (h k).mp hk
  change g * k = k * g
  apply Subtype.ext
  change g.val * k.val = k.val * g.val
  rw [← hb, ← hc, ← map_mul, ← map_mul, mul_comm b]

end ComplexChart

end EllipticPlanes

/-- Simple spectrum gives the full centralizer, and is forced by commutativity. -/
def RealEllipticRegularStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s) (E : ComplexChart e) (a : Points m),
    (Function.Injective (eigenvalues a) → E.HasFixedCentralizer a) ∧
    (E.AbelianFixed a → Function.Injective (eigenvalues a))

namespace RealEllipticRegularStatement

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s}
    (h : RealEllipticRegularStatement) (E : ComplexChart e)

include h

theorem abelian_iff (a : Points m) : E.AbelianFixed a ↔ Function.Injective (eigenvalues a) :=
  ⟨(h m d s e E a).2, fun ha => E.abelian_of_fixed ((h m d s e E a).1 ha)⟩

theorem centralizer_iff (a : Points m) : E.HasFixedCentralizer a ↔ E.AbelianFixed a :=
  ⟨E.abelian_of_fixed, fun ha => (h m d s e E a).1 ((h.abelian_iff E a).mp ha)⟩

theorem geometric_iff {u v : CompactElliptic m} (huv : geometric m u = geometric m v) :
    E.AbelianFixed (includeCircle m u) ↔ E.AbelianFixed (includeCircle m v) := by
  have hv := (fixed_iff_conjugate u v).mpr ((geometric_eq_iff u v).mp huv)
  have hw : eigenvalues (includeCircle m u) = eigenvalues (includeCircle m v) :=
    eigenvalues_congr fun i => congrArg Circle.toUnits (hv i)
  rw [h.abelian_iff, h.abelian_iff, hw]

theorem binary {d : ℝˣ} {s : PairSigns 0} {e : Chart d s} (E : ComplexChart e) (a : Points 0) :
    E.HasFixedCentralizer a := by
  apply (h 0 d s e E a).1
  intro i j hij
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j | rfl | norm_num [eigenvalues] at hij

end RealEllipticRegularStatement

end Langlands.Endoscopy.Real
