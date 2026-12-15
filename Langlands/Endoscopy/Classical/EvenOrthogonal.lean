import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Langlands.Group.Classical.SiegelParabolic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Even orthogonal groups and the middle plane

Coordinates for AGIKMS §§1.2 and A.3. The rank parameter is `m = n - 1`.
The two `none` coordinates are the binary plane, in the basis of trace and
trace-zero directions. See the companion page for the change to split coordinates.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

variable (m : ℕ) {F : Type*} [Field F] (d : Fˣ)

abbrev Half := Option (Fin m)
abbrev Index := Half m ⊕ Half m
abbrev Space (F : Type*) := Index m → F

/-- The symmetric pairing on `H^m ⊥ ⟨2, -2d⟩`. -/
def pairing (v w : Space m F) : F :=
  (∑ i : Fin m, (v (.inl (some i)) * w (.inr (some i)) +
    v (.inr (some i)) * w (.inl (some i)))) +
  2 * (v (.inl none) * w (.inl none) - d.val * v (.inr none) * w (.inr none))

def form : EpsilonHermitianForm (_root_.RingInvo.id F) 1 (Space m F) where
  toFun := pairing m d
  map_add_left' v w z := by
    simp only [pairing, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  map_smul_left' a v w := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add,
      ← Finset.mul_sum]
    ring
  conj_swap' v w := by
    change pairing m d w v = ((↑(1 : ℤˣ) : ℤ) : F) * pairing m d v w
    simp only [Units.val_one, Int.cast_one, one_mul, pairing]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring

/-- Gram matrix in the rational coordinates. -/
def gram : Matrix (Index m) (Index m) F :=
  Matrix.of fun i j => form m d (Pi.single i 1) (Pi.single j 1)

abbrev full := (form m d).isometryGroup

def det : full m d →* Fˣ := LinearEquiv.det.comp (full m d).subtype

abbrev special := (det m d).ker

/-- The linear reflection in the trace-zero coordinate. -/
def reflect (F : Type*) [Field F] : Space m F ≃ₗ[F] Space m F :=
  let f : Space m F → Space m F := fun v i => if i = .inr none then -v i else v i
  { toFun := f
    invFun := f
    left_inv := by intro v; funext i; by_cases h : i = .inr none <;> simp [f, h]
    right_inv := by intro v; funext i; by_cases h : i = .inr none <;> simp [f, h]
    map_add' := by intro v w; funext i; by_cases h : i = .inr none <;> simp [f, h, add_comm]
    map_smul' := by intro a v; funext i; by_cases h : i = .inr none <;> simp [f, h] }

/-- The element ε of the full group. -/
def epsilon : full m d := ⟨reflect m F, by
  intro v w
  change pairing m d (reflect m F v) (reflect m F w) = pairing m d v w
  simp [pairing, reflect]⟩

/-- Use the units of ℤ for the two-element component group. -/
def component : ℤˣ →* full m d where
  toFun s := if s = 1 then 1 else epsilon m d
  map_one' := ite_eq_left rfl
  map_mul' s t := by
    have h : epsilon m d * epsilon m d = 1 := by
      apply Subtype.ext
      exact LinearEquiv.ext (reflect m F).left_inv
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;> simp [h]

def action : ℤˣ →* MulAut (special m d) :=
  (MulAut.conjNormal (H := special m d)).comp (component m d)

/-- The homomorphism `(g,s) ↦ g ε^[(s=-1)]`. -/
def assemble : (special m d) ⋊[action m d] ℤˣ →* full m d :=
  SemidirectProduct.lift (special m d).subtype (component m d) (by intro s; rfl)

variable {m d}

def matrix (g : full m d) : Matrix (Index m) (Index m) F :=
  LinearMap.toMatrix' g.val.toLinearMap

variable (m)

/-- Span of the first `k` hyperbolic basis vectors, capped at `m`. -/
def flag (F : Type*) [Field F] (k : ℕ) : Submodule F (Space m F) :=
  Submodule.span F {v | ∃ i : Fin m, i.val < k ∧ v = Pi.single (.inl (some i)) 1}

/-- The completion on the line through `(r,1)` when `r² = d`. -/
def completion (r : F) : Submodule F (Space m F) :=
  flag m F m ⊔ Submodule.span F {Pi.single (.inl none) r + Pi.single (.inr none) 1}

variable (d)

/-- Stabilizer of the common flag inside SO. -/
def borel : Subgroup (special m d) :=
  ⨅ k : Fin (m + 1), ((form m d).siegelParabolic (flag m F k.val)).comap (special m d).subtype

/-- Number the split coordinates in the order used in Appendix A.3, starting at zero. -/
def position : Index m → ℕ
  | .inl (some i) => i.val
  | .inr (some i) => 2 * m + 1 - i.val
  | .inl none => m
  | .inr none => m + 1

variable {K : Type*} [Field K]

/-- Take `(x,y)` to `(x+r y,x-r y)` on the middle plane. -/
def changeBasis (r : K) : Matrix (Index m) (Index m) K :=
  Matrix.of fun i j => match i, j with
    | .inl none, .inr none => r
    | .inr none, .inl none => 1
    | .inr none, .inr none => -r
    | _, _ => if i = j then 1 else 0

/-- The source involution, exchanging exactly the two middle coordinates. -/
def middleSwap (K : Type*) [Field K] : Matrix (Index m) (Index m) K :=
  Matrix.of fun i j => if Equiv.swap (.inl none) (.inr none) i = j then 1 else 0

variable {m d}

/-- The matrix in split coordinates over a field containing a root `r` of `d`. -/
def sourceMatrix [Algebra F K] (r : K) (g : full m d) : Matrix (Index m) (Index m) K :=
  changeBasis m r * (matrix g).map (algebraMap F K) * (changeBasis m r)⁻¹

/-- The split diagonal element in rank one. -/
def binaryDiagonal (t : Fˣ) : Matrix (Index 0) (Index 0) F :=
  Matrix.diagonal (Sum.elim (fun _ => t.val) (fun _ => (t⁻¹).val))

variable (m)

abbrev dual := special m (1 : ℂˣ)

def dualAction : ℤˣ →* MulAut (dual m) := action m (1 : ℂˣ)

/-- Pull back the component action along a quadratic or trivial character. -/
def twist {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) : Γ →* MulAut (dual m) :=
  (dualAction m).comp χ

/-- Standard orthogonal realization of the twisted dual semidirect product. -/
def standard {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) :
    dual m ⋊[twist m χ] Γ →* full m (1 : ℂˣ) :=
  SemidirectProduct.lift (special m (1 : ℂˣ)).subtype ((component m (1 : ℂˣ)).comp χ)
    (by intro γ; rfl)

variable (d) [Algebra F K]

/-- The character of the action on the roots of `X²-d`. -/
def discrSign (r : K) (hr : r ^ 2 = algebraMap F K d.val) : (K ≃ₐ[F] K) →* ℤˣ := by
  classical
  have roots (σ : K ≃ₐ[F] K) : σ r = r ∨ σ r = -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hr, σ.commutes]
  refine { toFun := fun σ => if σ r = r then 1 else -1
           map_one' := by simp
           map_mul' := ?_ }
  intro σ τ
  by_cases h : -r = r
  · have fixed (γ : K ≃ₐ[F] K) : γ r = r := (roots γ).elim id (·.trans h)
    simp only [fixed, ite_true, one_mul]
  rcases roots σ with hs | hs <;> rcases roots τ with ht | ht <;>
    simp [AlgEquiv.mul_apply, ht, hs, h]

def galoisAction (r : K) (hr : r ^ 2 = algebraMap F K d.val) :
    (K ≃ₐ[F] K) →* MulAut (dual m) := twist m (discrSign d r hr)

end Langlands.Endoscopy.EvenOrthogonal
