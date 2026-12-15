import Langlands.Group.GL.TriangularParabolic
import Langlands.Group.GL.UpperUnipotent
import Langlands.Group.Unitary.Basic
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.Algebra.Group.AddChar

/-! # The split B and C matrix models and their pinned characters

AGIKMS §§1.2 and A.3, with indices starting at zero. Matrices act on columns.
-/

noncomputable section
namespace Langlands.Endoscopy.SplitBC

open GeneralLinear
open scoped _root_.Matrix
universe u v

inductive Family where
  | sp
  | oddSO
  deriving DecidableEq

def size (b : Family) (n : ℕ) : ℕ :=
  match b with
  | .sp => 2 * n
  | .oddSO => 2 * n + 1

abbrev Index (b : Family) (n : ℕ) := Fin (size b n)
abbrev Mat (b : Family) (n : ℕ) (F : Type*) := Matrix (Index b n) (Index b n) F

variable (b : Family) (n : ℕ) (F : Type u) [Field F]

/-- The alternating or symmetric antidiagonal of A.3. -/
def gram : Mat b n F := Matrix.of fun i j =>
  if j = i.rev then if b = .sp ∧ n ≤ i.val then -1 else 1 else 0

/-- Identity involution, and the determinant cut only for the odd orthogonal family. -/
def points : Subgroup (GeneralLinear (size b n) F) :=
  UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F) ⊓
    (if b = .oddSO then determinant.ker else ⊤)

/-- Initial coordinate spaces. The isotropic part has `k ≤ n`. -/
def flag (k : ℕ) : Submodule F (Index b n → F) :=
  Submodule.span F {v | ∃ i : Index b n, i.val < k ∧ v = Pi.single i 1}

def borel : Subgroup (points b n F) :=
  (upperTriangularSubgroup _ F).comap (points b n F).subtype

def unipotent : Subgroup (points b n F) :=
  (upperUnipotent _ F).comap (points b n F).subtype

variable {n F}

/-- First `n` positions of the standard basis. -/
def row (i : Fin n) : Index b n := ⟨i.val, by cases b <;> simp only [size] <;> omega⟩

def nextCol (i : Fin n) : Index b n := ⟨i.val + 1, by cases b <;> simp only [size] <;> omega⟩

/-- Eigenvalue at position `j` of a torus element in standard coordinates. -/
def weight (j : Index b n) : (Fin n → Fˣ) →* Fˣ :=
  if h : j.val < n then Pi.evalMonoidHom _ ⟨j.val, h⟩
  else if h' : j.rev.val < n then (Pi.evalMonoidHom _ ⟨j.rev.val, h'⟩)⁻¹
  else 1

/-- The parameterization of the diagonal torus in the ambient GL. -/
def diagonal : (Fin n → Fˣ) →* GeneralLinear (size b n) F :=
  let w : (Fin n → Fˣ) →* (Index b n → F) :=
    { toFun t j := (weight b j t).val
      map_one' := by ext j; simp
      map_mul' := by intro s t; ext j; simp }
  ((Matrix.diagonalRingHom (Index b n) F).toMonoidHom.comp w).toHomUnits

def torus (n : ℕ) (F : Type u) [Field F] : Subgroup (points b n F) :=
  (diagonal (n := n) (F := F) b).range.comap (points b n F).subtype

/-- The final root is `2 eₙ` for Sp and `eₙ` for odd SO. -/
def simpleRoot (i : Fin n) : (Fin n → Fˣ) →* Fˣ :=
  if h : i.val + 1 < n then Pi.evalMonoidHom _ i / Pi.evalMonoidHom _ ⟨i.val + 1, h⟩
  else if b = .sp then (Pi.evalMonoidHom _ i) ^ 2 else Pi.evalMonoidHom _ i

/-- The A.3 root vector. For the final symplectic root the reflected entry is omitted. -/
def rootVector (F : Type u) [Field F] (i : Fin n) : Mat b n F :=
  Matrix.single (row b i) (nextCol b i) 1 -
    if b = .sp ∧ i.val + 1 = n then 0
    else Matrix.single (nextCol b i).rev (row b i).rev 1

/-- Exponentiation in coordinates, including the quadratic term for the short B root. -/
def rootMatrix (i : Fin n) (x : F) : Mat b n F :=
  1 + x • rootVector b F i -
    if b = .oddSO ∧ i.val + 1 = n then Matrix.single (row b i) (row b i).rev (x ^ 2 / 2)
    else 0

/-- The precise laws needed to bundle the displayed matrix polynomial. -/
def RootLaws (F : Type u) [Field F] (i : Fin n) : Prop :=
  rootMatrix b i (0 : F) = 1 ∧
  (∀ x y : F, rootMatrix b i (x + y) = rootMatrix b i x * rootMatrix b i y) ∧
  ∀ (x : F) (g : GeneralLinear (size b n) F), g.val = rootMatrix b i x →
    g ∈ points b n F ∧ g ∈ upperUnipotent _ F

/-- The pinned homomorphism into U given the matrix laws, with no choice of lift. -/
def rootHom (i : Fin n) (h : RootLaws b F i) : Multiplicative F →* unipotent b n F :=
  let f : Multiplicative F →* Mat b n F :=
    { toFun x := rootMatrix b i x.toAdd
      map_one' := h.1
      map_mul' x y := h.2.1 x.toAdd y.toAdd }
  let g := f.toHomUnits
  let u := g.codRestrict (points b n F) fun x => (h.2.2 x.toAdd (g x) rfl).1
  u.codRestrict (unipotent b n F) fun x => (h.2.2 x.toAdd (g x) rfl).2

private def adjacent (d k : ℕ) (hk : k + 1 < d) : upperUnipotent d F →* Multiplicative F :=
  match d with
  | 0 => by omega
  | m + 1 => UpperUnipotent.adjacentEntry ⟨k, by omega⟩

/-- Read just the first `n` adjacent entries in dimension `size b n`. -/
def coordinate (i : Fin n) : unipotent b n F →* Multiplicative F :=
  (adjacent (size b n) i.val (nextCol b i).isLt).comp
    ((points b n F).subtype.subgroupComap (upperUnipotent _ F))

/-- The pinned character. Nontriviality of ψ is required for genericity. -/
def whittaker (n : ℕ) (ψ : AddChar F ℂ) : unipotent b n F →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp (∏ i : Fin n, coordinate b i)

/-- Specialization of the algebraic Whittaker model to the given splitting. -/
abbrev functionals {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ψ : AddChar F ℂ) (π : Representation ℂ (points b n F) V) :=
  Whittaker.functionals (unipotent b n F) (whittaker b n ψ) π

/-- Duality exchanges the two matrix families. -/
def opposite : Family := match b with
  | .sp => .oddSO
  | .oddSO => .sp

abbrev dual (n : ℕ) := points (opposite b) n ℂ

def standard (n : ℕ) : dual b n →* GeneralLinear (size (opposite b) n) ℂ :=
  (dual b n).subtype

end Langlands.Endoscopy.SplitBC
