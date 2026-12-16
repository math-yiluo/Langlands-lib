import Langlands.Endoscopy.Real.RealEllipticEmbeddingStatement
import Langlands.Endoscopy.Real.RealEllipticCohomologyStatement

/-! # Isotropic coordinates for signed real plane embeddings -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology

namespace EllipticPlanes

abbrev Pairs (m : ℕ) := Half m → ℂ × ℂ

def complexUnit (d : ℝˣ) : ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom d

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m}

def realVector (x : Space m ℝ) : Space m ℂ := fun i => x i

def cross (x y : Pairs m) : ℂ := ∑ i, ((x i).1 * (y i).2 + (x i).2 * (y i).1)

/-- On an isotropic pair conjugation interchanges the two lines with a common sign. -/
def descent (s : PairSigns m) (x : Pairs m) : Pairs m := fun i =>
  ((ellipticSigns m s i).val * star (x i).2, (ellipticSigns m s i).val * star (x i).1)

/-- A complex linear extension of the specified real coordinates into the split model. -/
structure ComplexChart (e : Chart d s) where
  coord : Space m ℂ ≃ₗ[ℂ] Pairs m
  real (x : Space m ℝ) (i : Half m) :
    coord (realVector x) i = (e.coord x i, (ellipticSigns m s i).val * star (e.coord x i))
  isometry (x y : Space m ℂ) : cross (coord x) (coord y) = pairing m (complexUnit d) x y
  conjugation (x : Space m ℂ) : coord (star x) = descent s (coord x)

theorem real_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {a b : Space m ℂ ≃ₗ[ℂ] M} (h : ∀ x : Space m ℝ, a (realVector x) = b (realVector x)) : a = b := by
  apply LinearEquiv.ext
  intro x
  have hx : x = realVector (fun i => (x i).re) + Complex.I • realVector (fun i => (x i).im) := by
    funext i
    change x i = ↑(x i).re + Complex.I * ↑(x i).im
    rw [mul_comm, Complex.re_add_im]
  rw [hx, map_add, map_add, map_smul, map_smul, h, h]

instance {e : Chart d s} : Subsingleton (ComplexChart e) where
  allEq E F := by
    have hc : E.coord = F.coord := real_ext fun x => funext fun i => (E.real x i).trans (F.real x i).symm
    cases E
    cases F
    congr

/-- The full group of complex torus points acts on each pair with inverse weights. -/
def scale (a : Points m) : Pairs m ≃ₗ[ℂ] Pairs m where
  toFun x i := pairScale (a i) (x i)
  invFun x i := pairScale ((a i)⁻¹) (x i)
  left_inv x := by funext i; simp [pairScale]
  right_inv x := by funext i; simp [pairScale]
  map_add' x y := by funext i; simp [pairScale, mul_add]
  map_smul' c x := by funext i; apply Prod.ext <;> simp [pairScale, mul_left_comm]

theorem cross_scale (a : Points m) (x y : Pairs m) :
    cross (scale a x) (scale a y) = cross x y := by
  apply Finset.sum_congr rfl
  intro i _
  change ((a i).val * (x i).1) * (((a i)⁻¹).val * (y i).2) +
    (((a i)⁻¹).val * (x i).2) * ((a i).val * (y i).1) = _
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((a i)⁻¹).val, Units.mul_inv, Units.inv_mul, one_mul, one_mul]

theorem descent_scale (s : PairSigns m) (a : Points m) (x : Pairs m) :
    descent s (scale a x) = scale (sigma m a) (descent s x) := by
  funext i
  apply Prod.ext <;> simp [descent, scale, pairScale, sigma, ← Units.coe_star] <;> ring

namespace ComplexChart

variable {e : Chart d s} {f : Chart d t} (E : ComplexChart e) (F : ComplexChart f)

/-- Complex orthogonal transition using the same ordered isotropic axes. -/
def transition : full m (complexUnit d) :=
  ⟨E.coord.trans F.coord.symm, by
    intro x y
    change pairing _ _ (F.coord.symm (E.coord x)) (F.coord.symm (E.coord y)) = pairing _ _ x y
    rw [← F.isometry, F.coord.apply_symm_apply, F.coord.apply_symm_apply, E.isometry]⟩

theorem transition_apply (x : Space m ℂ) : F.coord ((E.transition F).val x) = E.coord x :=
  F.coord.apply_symm_apply _

theorem transition_mul {r : PairSigns m} {g : Chart d r} (G : ComplexChart g) :
    F.transition G * E.transition F = E.transition G := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply G.coord.injective
  change G.coord ((F.transition G).val ((E.transition F).val x)) = _
  rw [transition_apply, transition_apply, transition_apply]

theorem transition_real (h : s = t) (x : Space m ℝ) :
    (E.transition F).val (realVector x) = realVector ((e.transport f h).val x) := by
  apply F.coord.injective
  rw [transition_apply]
  funext i
  rw [E.real, F.real, e.transport_apply, congrArg (ellipticSigns m) h]

theorem transition_det (h : s = t) :
    (det m (complexUnit d) (E.transition F)).val = (↑(e.orientation f).val : ℂ) := by
  have hm : matrix (E.transition F) = (matrix (e.transport f h)).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [matrix, Matrix.map_apply, matrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have hj : (Pi.single j 1 : Space m ℂ) = realVector (Pi.single j 1) := by
      funext k
      by_cases hk : k = j <;> simp [realVector, hk]
    rw [hj]
    exact congrFun (E.transition_real F h (Pi.single j 1)) i
  rw [← matrix_det, hm, ← Chart.transport_det e f h, ← matrix_det]
  exact ((algebraMap ℝ ℂ).map_det (matrix (e.transport f h))).symm

/-- Complex extension of the marked compact rotations. -/
def rotate : Points m →* full m (complexUnit d) where
  toFun a := ⟨E.coord.trans ((scale a).trans E.coord.symm), by
    intro x y
    change pairing _ _ (E.coord.symm (scale a (E.coord x)))
      (E.coord.symm (scale a (E.coord y))) = pairing _ _ x y
    rw [← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply, cross_scale, E.isometry]⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply E.coord.injective
    change E.coord (E.coord.symm (scale 1 (E.coord x))) = E.coord x
    rw [E.coord.apply_symm_apply]
    funext i
    simp [scale, pairScale]
  map_mul' a b := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply E.coord.injective
    change E.coord (E.coord.symm (scale (a * b) (E.coord x))) =
      E.coord (E.coord.symm (scale a (E.coord (E.coord.symm (scale b (E.coord x))))))
    simp only [E.coord.apply_symm_apply]
    funext i
    simp [scale, pairScale, mul_assoc, mul_left_comm]

theorem rotate_apply (a : Points m) (x : Space m ℂ) :
    E.coord ((E.rotate a).val x) = scale a (E.coord x) := E.coord.apply_symm_apply _

theorem rotate_special (a : Points m) : E.rotate a ∈ special m (complexUnit d) := by
  choose b hb using fun i => CompactBinary.complex_square (a i)
  have ha : b ^ 2 = a := by rw [sq]; exact funext hb
  change det m (complexUnit d) (E.rotate a) = 1
  rw [← ha, map_pow, map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact sq_eq_one_iff.mpr (det_eq_one_or_neg_one _)

theorem rotate_injective : Function.Injective E.rotate := by
  intro a b h
  let x := E.coord.symm (fun _ => (1, 1))
  have hx := E.rotate_apply a x
  rw [h, E.rotate_apply] at hx
  unfold x at hx
  rw [E.coord.apply_symm_apply] at hx
  funext i
  apply Units.ext
  simpa [scale, pairScale] using congrArg Prod.fst (congrFun hx.symm i)

theorem rotate_real (u : CompactElliptic m) (x : Space m ℝ) :
    (E.rotate (includeCircle m u)).val (realVector x) = realVector ((e.rotate u).val x) := by
  apply E.coord.injective
  rw [rotate_apply]
  funext i
  change pairScale (Circle.toUnits (u i)) (E.coord (realVector x) i) = _
  rw [E.real, E.real, e.rotate_apply]
  apply Prod.ext
  · rfl
  · change ((u i)⁻¹ : Circle).val * _ = _
    rw [Circle.coe_inv_eq_conj, star_mul, Complex.star_def]
    ring

end ComplexChart

end EllipticPlanes

open EllipticPlanes

/-- Every ordered plane chart admits split complex coordinates compatible with its
real structure, the ambient quadratic form and the two isotropic lines of each plane. -/
def RealEllipticComplexificationStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s), Nonempty (ComplexChart e)

end Langlands.Endoscopy.Real
