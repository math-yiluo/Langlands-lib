import Langlands.Global.AdelicGroupPoints
import Langlands.Global.RankinSelberg.EqualAnalyticPoissonGL
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability

/-! # Adelic Fourier transformation and Poisson summation under conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic GroupScheme

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {n : ℕ} (c : Lie.FiniteCoordinates G n)

/-- Coordinates as one row, over any coefficient algebra. -/
def lieRow (A : CommAlgCat.{u} k) :
    Additive (lieKernel G A) ≃ Matrix (Fin 1) (Fin n) A where
  toFun x := Matrix.of fun _ => c.equiv A x
  invFun y := (c.equiv A).symm (y 0)
  left_inv x := (c.equiv A).symm_apply_apply x
  right_inv y := by
    ext i j
    rw [Subsingleton.elim i 0]
    exact congrFun ((c.equiv A).apply_symm_apply (y 0)) j

/-- The matrix acting on the right on Lie rows under `Ad(g)`. -/
def adjointRowMatrix (g : AdelicGroupPoints k G) : AdelicGL k n :=
  GeneralLinear.inverseTranspose n (Adeles k)
    (((Lie.adjointRepresentation c).affineMatrix (.of k (Adeles k)) g)⁻¹)

/-- A nonsingular rational Gram matrix preserved by all adelic adjoint actions. -/
def IsInvariantGram (B : RationalGL k n) : Prop :=
  B.valᵀ = B.val ∧ ∀ g : AdelicGroupPoints k G,
    let M := adjointRowMatrix c g
    M.val * (AdelicGL.rational k n B).val * M.valᵀ = (AdelicGL.rational k n B).val

/-- Schwartz–Bruhat tests on the actual adelic Lie kernel in the given coordinates. -/
def IsLieSchwartz (f : Additive (lieKernel G (Adeles k)) → ℂ) : Prop :=
  (fun z => f ((lieRow c (.of k (Adeles k))).symm z)) ∈ schwartzBruhat k n

/-- Positive-character transform for the rational form with matrix `B`, using
covolume-one additive Haar measure in the chosen rational coordinates. -/
def lieFourier (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ)
    (f : Additive (lieKernel G (Adeles k)) → ℂ) (x : Additive (lieKernel G (Adeles k))) : ℂ :=
  fourierTransform k n ψ (fun z => f ((lieRow c (.of k (Adeles k))).symm z))
    (lieRow c (.of k (Adeles k)) x * (AdelicGL.rational k n B).val)

/-- Evaluate on the conjugate of a diagonal Lie vector. -/
def conjugateValue (g : AdelicGroupPoints k G) (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (x : Additive (lieKernel G k)) : ℂ :=
  f (adjoint G (Adeles k) g (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) x))

/-- Both rational sums converge absolutely and have the same value at every
adelic conjugator. -/
def AdjointPoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → ∀ g : AdelicGroupPoints k G,
    Summable (conjugateValue g f) ∧
    HasSum (conjugateValue g (lieFourier c B ψ f)) (∑' x, conjugateValue g f x)

end Langlands.Endoscopy.LieGlobal
