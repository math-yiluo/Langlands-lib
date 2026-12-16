import Langlands.Endoscopy.Real.CompactBinaryPacketStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof

/-! # Compact rotations in a real quasi-split even orthogonal space -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

namespace EllipticPlanes

abbrev Planes (m : ℕ) := Half m → ℂ

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m}

/-- Each coordinate is a real plane of the specified sign. -/
def signed (s : PairSigns m) (x y : Planes m) : ℝ :=
  ∑ i, 2 * ((s i : ℤ) : ℝ) * (x i * star (y i)).re

/-- An ordered system of orthogonal complex coordinates on the real quadratic space. -/
structure Chart (d : ℝˣ) (s : PairSigns m) where
  coord : Space m ℝ ≃ₗ[ℝ] Planes m
  isometry : ∀ x y, signed s (coord x) (coord y) = pairing m d x y

/-- Dimension of a maximal positive subspace in the given hyperbolic and binary model. -/
def positiveIndex (m : ℕ) (d : ℝˣ) : ℕ := m + if 0 < d.val then 1 else 2

def positivePlanes (s : PairSigns m) : ℕ := Fintype.card {i // s i = 1}

/-- Rotation in every coordinate, with the circle labelled by the same index as the plane. -/
def rotation (t : CompactElliptic m) : Planes m ≃ₗ[ℝ] Planes m where
  toFun x i := (t i : ℂ) * x i
  invFun x i := ((t i)⁻¹ : Circle) * x i
  left_inv x := by
    funext i
    change (((t i)⁻¹ : Circle) : ℂ) * ((t i : ℂ) * x i) = x i
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv x := by
    funext i
    change (t i : ℂ) * ((((t i)⁻¹ : Circle) : ℂ) * x i) = x i
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [Complex.real_smul, mul_left_comm]

theorem signed_rotation (t : CompactElliptic m) (x y : Planes m) :
    signed s (rotation t x) (rotation t y) = signed s x y := by
  apply Finset.sum_congr rfl
  intro i _
  change _ * ((t i : ℂ) * x i * star ((t i : ℂ) * y i)).re = _
  rw [star_mul, mul_comm (star (y i)), mul_mul_mul_comm, Complex.star_def,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]

namespace Chart

variable (e : Chart d s)

/-- Rotations transported to the original orthogonal group. -/
def rotate : CompactElliptic m →* full m d where
  toFun t := ⟨e.coord.trans ((rotation t).trans e.coord.symm), by
    intro x y
    change pairing m d (e.coord.symm (rotation t (e.coord x)))
      (e.coord.symm (rotation t (e.coord y))) = pairing m d x y
    rw [← e.isometry, e.coord.apply_symm_apply, e.coord.apply_symm_apply, signed_rotation,
      e.isometry]⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply e.coord.injective
    change e.coord (e.coord.symm (rotation 1 (e.coord x))) = e.coord x
    rw [e.coord.apply_symm_apply]
    funext i
    change ((1 : Circle) : ℂ) * e.coord x i = _
    rw [Circle.coe_one, one_mul]
  map_mul' t u := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply e.coord.injective
    change e.coord (e.coord.symm (rotation (t * u) (e.coord x))) =
      e.coord (e.coord.symm (rotation t (e.coord (e.coord.symm (rotation u (e.coord x))))))
    simp only [e.coord.apply_symm_apply]
    funext i
    exact (congrArg (· * e.coord x i) (Circle.coe_mul (t i) (u i))).trans (mul_assoc _ _ _)

theorem rotate_apply (t : CompactElliptic m) (x : Space m ℝ) (i : Half m) :
    e.coord ((e.rotate t).val x) i = (t i : ℂ) * e.coord x i :=
  congrFun (e.coord.apply_symm_apply (rotation t (e.coord x))) i

theorem rotate_injective : Function.Injective e.rotate := by
  intro t u h
  funext i
  apply Circle.ext
  have he := e.rotate_apply t (e.coord.symm 1) i
  rw [h, e.rotate_apply, e.coord.apply_symm_apply, Pi.one_apply, mul_one, mul_one] at he
  exact he.symm

theorem rotate_special (t : CompactElliptic m) : e.rotate t ∈ special m d := by
  choose u hu using fun i => CompactBinary.circle_square_surjective (t i)
  have ht : u ^ 2 = t := funext hu
  change det m d (e.rotate t) = 1
  rw [← ht, map_pow, map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact sq_eq_one_iff.mpr (det_eq_one_or_neg_one _)

theorem continuous_rotate_apply (x : Space m ℝ) :
    Continuous (fun t => (e.rotate t).val x) := by
  apply e.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (f := fun t => rotation t (e.coord x))
  exact continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const

theorem continuous_rotate : Continuous e.rotate := by
  have hc : Continuous (fun t => (realFullGL m d (e.rotate t)).val) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun t => LinearMap.toMatrix' (e.rotate t).val.toLinearMap i j)
    simp only [LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp (e.continuous_rotate_apply (Pi.single j 1))
  apply continuous_induced_rng.mpr
  change Continuous (fun t => realFullGL m d (e.rotate t))
  apply Units.continuous_iff.mpr
  refine ⟨hc, ?_⟩
  simp only [← map_inv]
  exact hc.comp continuous_inv

/-- The rotation homomorphism into the special orthogonal group on real points. -/
def embed : CompactElliptic m →ₜ* special m d where
  toFun t := ⟨e.rotate t, e.rotate_special t⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' t u := Subtype.ext (map_mul _ t u)
  continuous_toFun := e.continuous_rotate.subtype_mk _

theorem embed_injective : Function.Injective e.embed :=
  fun _ _ h => e.rotate_injective (congrArg Subtype.val h)

theorem embed_apply (t : CompactElliptic m) (x : Space m ℝ) (i : Half m) :
    e.coord ((e.embed t).val.val x) i = (t i : ℂ) * e.coord x i := e.rotate_apply t x i

end Chart

end EllipticPlanes

open EllipticPlanes

/-- Signature test for a specified ordered family of definite planes, and the real
signed discriminant test for the existence of such a decomposition. -/
def RealEllipticSignatureStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ),
    (∀ s : PairSigns m, Nonempty (Chart d s) ↔ 2 * positivePlanes s = positiveIndex m d) ∧
    ((∃ s : PairSigns m, Nonempty (Chart d s)) ↔ 0 < (-1 : ℝ) ^ (m + 1) * d.val)

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m}

theorem RealEllipticSignatureStatement.rotations (h : RealEllipticSignatureStatement)
    (hs : 2 * positivePlanes s = positiveIndex m d) :
    ∃ (e : Chart d s) (r : CompactElliptic m →ₜ* special m d), Function.Injective r ∧
      ∀ t x i, e.coord ((r t).val.val x) i = (t i : ℂ) * e.coord x i := by
  obtain ⟨e⟩ := ((h m d).1 s).mpr hs
  exact ⟨e, e.embed, e.embed_injective, e.embed_apply⟩

open Weil.Archimedean Parameter

theorem RealEllipticSignatureStatement.of_discrete (h : RealEllipticSignatureStatement)
    (hd : RealDiscreteDiscriminantStatement) (hb : OrthogonalBlockExistenceStatement.{0})
    (hc : CommutingSemisimplicityStatement.{0,0,0}) {a : ℂ} {ha : a ^ 2 = algebraMap ℝ ℂ d.val}
    (φ : OrthogonalSection m (realDiscriminant d a ha))
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) (hf : Finite φ.dualCentralizer) :
    ∃ s : PairSigns m, Nonempty (Chart d s) :=
  (h m d).2.mpr (hd.sign hb hc φ hφ hf)

end Langlands.Endoscopy.Real
