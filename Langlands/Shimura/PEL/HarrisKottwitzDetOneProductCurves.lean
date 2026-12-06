import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzProductCentralCover
import Langlands.Shimura.PEL.HarrisKottwitzTracelessInfinitesimal
import Langlands.Shimura.Unitary.SignatureDetOneLie

/-! # Differentiating along the determinant-one product -/

noncomputable section

open NormedSpace
open scoped LieAlgebra.Pi Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section Signature

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "rankAt" i => harrisPositiveRank n d i
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Real Lie directions of the determinant-one factors. -/
abbrev HarrisDetOneProductRealLie (n : ℕ) {I : Type*} [DecidableEq I] (d : I) :=
  ∀ i : I, signatureDetOneLie n (harrisPositiveRank n d i)

/-- Interpretation of a real determinant-one direction in the Harris matrix Lie algebra. -/
def harrisDetOneProductLieDirection (X : HarrisDetOneProductRealLie n d) :
    HarrisUnitaryLieAlgebra n I :=
  harrisTracelessLieInclusion (fun i => signatureDetOneLieInclusion (rankAt i) (X i))

@[simp] theorem harrisDetOneProductLieDirection_matrix (X : HarrisDetOneProductRealLie n d)
    (i : I) : (harrisDetOneProductLieDirection d X).matrices i = (X i).val := rfl

theorem harrisDetOneProductLieDirection_mem_realForm (X : HarrisDetOneProductRealLie n d) :
    harrisDetOneProductLieDirection d X ∈ harrisUnitaryRealForm n I d := by
  change (fun i => (X i).val) + harrisArchimedeanInvolution n I d (fun i => (X i).val) = 0
  funext i
  change (X i).val + signatureAdjoint n (rankAt i) (X i).val = (0 : Mat)
  rw [(X i).property.1, add_neg_cancel]

/-- The exponential curve of a real direction in the determinant-one product. -/
def harrisDetOneProductExpCurve (X : HarrisDetOneProductRealLie n d) (t : ℝ) :
    HarrisDetOneProduct n d :=
  fun i => signatureDetOneLieCurve (rankAt i) (X i) t

theorem harrisSignatureDetOneProductInclusion_expCurve (X : HarrisDetOneProductRealLie n d)
    (t : ℝ) :
    harrisSignatureDetOneProductInclusion n d (harrisDetOneProductExpCurve d X t) =
      harrisUnitaryExpCurve (harrisDetOneProductLieDirection d X)
        (harrisDetOneProductLieDirection_mem_realForm d X) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  let g := harrisDetOneProductExpCurve d X t
  have h := congrArg (fun u : signatureUnitary n (rankAt i) => u.val.val)
    (harrisSignatureDetOneProductInclusion_component n d g i)
  change (harrisSignatureDetOneProductInclusion n d g).val.val i = (g i).val.val.val at h
  change (harrisSignatureDetOneProductInclusion n d g).val.val i =
    exp (t • (harrisDetOneProductLieDirection d X).matrices i)
  rw [h, harrisDetOneProductLieDirection_matrix]
  exact signatureDetOneLieCurve_matrix (rankAt i) (X i) t

end Signature

section NormOne

open NumberField _root_.Algebra
open scoped Classical

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

set_option quotPrecheck false in
local notation "d" => C.distinguished

/-- On the determinant-one product the differentiated norm-one action is its restriction to the
traceless directions. -/
theorem NormOneRealRepresentation.differentiates_detOneProduct
    {hr : 3 ≤ n ∨ ∃ i, i ≠ d} (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (X : HarrisDetOneProductRealLie n d)
    (x : (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action)).toSubmodule) :
    HasDerivAt (fun t : ℝ => R.action ((harrisNormOneGroupChart D C hr).symm
      (harrisSignatureDetOneProductInclusion n d (harrisDetOneProductExpCurve d X t))) (x : R.Space))
      (R.lie (harrisDetOneProductLieDirection d X) x : R.Space) 0 := by
  simpa only [harrisSignatureDetOneProductInclusion_expCurve] using
    R.differentiates (harrisDetOneProductLieDirection d X)
      (harrisDetOneProductLieDirection_mem_realForm d X) x

end NormOne

end Langlands.Shimura.KottwitzReal
