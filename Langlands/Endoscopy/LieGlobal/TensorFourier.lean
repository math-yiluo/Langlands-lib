import Langlands.Endoscopy.LieGlobal.Poisson
import Langlands.Global.RankinSelberg.ArchimedeanSchwartzAssembly
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationReduction
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Exact Fourier products on the adelic Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualSchwartzTensor
open Global.HeckeFunctionalEquation Global.CompletionPadic HarmonicAnalysis

universe u

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

/-- The adelic point of the general linear group given by a rational Gram matrix. -/
def gramPoint (B : RationalGL k n) : Points k n :=
  AdelicGroupPoints.rational k (RankinSelbergGlobal.Scheme k n)
    ((GeneralLinearGroupPoints.rationalEquiv k n).symm B)

/-- The real row transform with the Gram substitution and determinant factor. -/
def realGramTransform (B : RationalGL k n) (v : {v : InfinitePlace k // v.IsReal})
    (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  let A := (realComponent k n v (gramPoint B)).val
  (Real.sqrt (ArchimedeanLocal.realNormalizedAbs A.det) : ℂ) *
    ArchimedeanLocal.realFourierTransform 1 f (x ᵥ* A)

/-- The complex row transform with the Gram substitution and the square root
of the normalized absolute determinant, i.e. the usual complex modulus. -/
def complexGramTransform (B : RationalGL k n) (w : {v : InfinitePlace k // v.IsComplex})
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  let A := (complexComponent k n w (gramPoint B)).val
  (Real.sqrt (ArchimedeanLocal.complexNormalizedAbs A.det) : ℂ) *
    ArchimedeanLocal.complexFourierTransform 1 f (x ᵥ* A)

/-- The positive-sign Fourier transform for the local Gram pairing, with its own
self-dual measure and the finite component of the standard adelic character. -/
def finiteGramTransform (B : RationalGL k n) (v : FinitePlace k)
    (f : (Fin n → FiniteCompletion k v) → ℂ) (x : Fin n → FiniteCompletion k v) : ℂ :=
  letI := (padicField v).canonicalTopologicalData.topology
  letI : MeasurableSpace (padicField v).Carrier := borel _
  let e := UnitConjugation.pairingCharacter (standardFiniteAdditiveComponent k v)
    (finiteComponent k n v (gramPoint B)).val.toBilin'
  bicharacterFourier (selfDualMeasure e) e f x

/-- The exact local product for the transform in Lie Poisson summation, uniformly
in the enlarged finite set of places and the local tests. -/
def TensorFourierStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k],
    IsStandardAdditiveCharacter k (standardGlobalAdditiveCharacter k).complex ∧
    ∀ {n : ℕ} (B : RationalGL k n), B.valᵀ = B.val →
    ∃ S₀ : Finset (FinitePlace k), ∀ S : Finset (FinitePlace k), S₀ ⊆ S →
    ∀ (ΦR : {v : InfinitePlace k // v.IsReal} → SchwartzMap (Fin n → ℝ) ℂ)
      (ΦC : {v : InfinitePlace k // v.IsComplex} → SchwartzMap (Fin n → ℂ) ℂ)
      (Φv : (v : FinitePlace k) → (Fin n → FiniteCompletion k v) → ℂ),
      (∀ v ∈ S, IsLocallyConstant (Φv v) ∧ HasCompactSupport (Φv v)) →
    ∀ {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
      (c : GroupScheme.Lie.FiniteCoordinates G n),
      let r := lieRow c (.of k (Adeles k))
      let f := restrictedTensor k n S ΦR ΦC Φv ∘ r
      IsLieSchwartz c f ∧ ∀ x,
        lieFourier c B (standardGlobalAdditiveCharacter k).complex f x =
          (integralOutside k n S).indicator (fun y =>
            (∏ v, realGramTransform B v (ΦR v) (realRowCoordinates k n v y)) *
            (∏ w, complexGramTransform B w (ΦC w) (complexRowCoordinates k n w y)) *
            ∏ v : S, finiteGramTransform B v.1 (Φv v.1) (localCoordinates k n v.1 y)) (r x)

end Langlands.Endoscopy.LieGlobal
