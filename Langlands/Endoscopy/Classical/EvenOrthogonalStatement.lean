import Langlands.Endoscopy.Classical.EvenOrthogonal
import Langlands.GroupScheme.OrthogonalMatrix.Basic
import Langlands.LinearAlgebra.EpsilonHermitian.Witt
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The two components of a quasi-split even orthogonal group

Targets for the matrix description in AGIKMS §§1.2 and A.3, its complex dual
and the split binary specialization. The rank is always `m + 1`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

open GroupScheme.OrthogonalMatrix
open scoped _root_.Matrix

universe u v

/-- Nondegeneracy, signed Gram determinant and the two Witt indices. -/
def GeometryStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    (form m d).Nondegenerate ∧
    (-1 : F) ^ (m + 1) * (gram m d).det = 4 * d.val ∧
    (¬ IsSquare d.val → (form m d).wittIndex = m) ∧
    (IsSquare d.val → (form m d).wittIndex = m + 1)

/-- Identification with the two determinant fibres and the split extension. -/
def ComponentStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    det m d (epsilon m d) = -1 ∧ epsilon m d ^ 2 = 1 ∧
    (∀ g : full m d, (matrix g).det = (det m d g).val ∧
      (g ∈ special m d ↔ (matrix g).det = 1) ∧
      (g ∉ special m d ↔ (matrix g).det = -1) ∧
      ((matrix g).det = -1 ↔ ∃ h : special m d, g = h.val * epsilon m d)) ∧
    Function.Bijective (assemble m d) ∧
    (∀ g : special m d, (action m d (-1) g).val = epsilon m d * g.val * (epsilon m d)⁻¹)

/-- Common isotropic flag and the exchanged split completions. -/
def FlagStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    (∀ k ≤ m, Module.finrank F (flag m F k) = k ∧
      (form m d).IsTotallyIsotropic (flag m F k) ∧
      epsilon m d ∈ (form m d).siegelParabolic (flag m F k)) ∧
    (∀ g : special m d, action m d (-1) g ∈ borel m d ↔ g ∈ borel m d) ∧
    (∀ r : F, r ^ 2 = d.val →
      Module.finrank F (completion m r) = m + 1 ∧
      (form m d).IsTotallyIsotropic (completion m r) ∧
      completion m r ≠ completion m (-r) ∧
      (completion m r).map (epsilon m d).val.toLinearMap = completion m (-r) ∧
      ∀ g ∈ borel m d, g.val ∈ (form m d).siegelParabolic (completion m r))

/-- The rational matrices in split coordinates, with Galois descent as in A.3. -/
def SourceStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ)
    (K : Type v) [Field K] [Algebra F K] [IsGalois F K] (r : K),
    r ^ 2 = algebraMap F K d.val →
    let C := changeBasis m r
    let J := polarMatrix (Half m) K
    let E := middleSwap m K
    IsUnit C ∧ Cᵀ * J * C = (gram m d).map (algebraMap F K) ∧
    sourceMatrix r (epsilon m d) = E ∧
    Function.Injective (sourceMatrix (m := m) (d := d) r) ∧
    (∀ g h : full m d, sourceMatrix r (g * h) = sourceMatrix r g * sourceMatrix r h) ∧
    (∀ g : full m d, (sourceMatrix r g).det = algebraMap F K (det m d g).val) ∧
    (∀ g : special m d, g ∈ borel m d ↔ (sourceMatrix r g.val).BlockTriangular (position m)) ∧
    (∀ A : Matrix (Index m) (Index m) K,
      (∃ g : full m d, sourceMatrix r g = A) ↔
        Aᵀ * J * A = J ∧ ∀ σ : K ≃ₐ[F] K,
          (σ r = r → A.map σ = A) ∧ (σ r = -r → A.map σ = E * A * E))

/-- Comparison with the Library's split quadratic group on row vectors. -/
def SplitComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (r : F), r ^ 2 = d.val →
    ∃ e : full m d ≃* orthogonalGroup (Half m) F,
      ∀ g : full m d, (e g).val = sourceMatrix r g ∧
        (g ∈ special m d ↔ (e g).val.det = 1)

/-- A genuine outer involution, with trivial Galois action exactly for split discriminant. -/
def DualStatement : Prop :=
  ∀ m : ℕ,
    dualAction m (-1) ^ 2 = 1 ∧
    (∀ g : dual m, dualAction m (-1) ≠ MulAut.conj g) ∧
    (∀ (F : Type u) [Field F] [CharZero F] (d : Fˣ)
        (K : Type v) [Field K] [Algebra F K] [IsGalois F K]
        (r : K) (hr : r ^ 2 = algebraMap F K d.val),
      (galoisAction m d r hr = 1 ↔ IsSquare d.val) ∧
      (∀ σ : K ≃ₐ[F] K, (σ r = r → galoisAction m d r hr σ = 1) ∧
        (σ r = -r → galoisAction m d r hr σ = dualAction m (-1))) ∧
      (∀ z : dual m ⋊[galoisAction m d r hr] (K ≃ₐ[F] K),
        (det m (1 : ℂˣ) (standard m (discrSign d r hr) z)).val =
          ((discrSign d r hr z.right : ℤ) : ℂ)))

/-- The full split SO₂ torus and the parameter inversion induced by ε. -/
def BinaryStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : Fˣ) (r : F), r ^ 2 = d.val →
    ∃ e : Fˣ ≃* special 0 d, ∀ t : Fˣ,
      sourceMatrix r (e t).val = binaryDiagonal t ∧
      action 0 d (-1) (e t) = e (t⁻¹)

end Langlands.Endoscopy.EvenOrthogonal
