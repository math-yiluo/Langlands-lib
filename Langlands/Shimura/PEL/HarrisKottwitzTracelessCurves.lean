import Langlands.Shimura.PEL.HarrisKottwitzTracelessInfinitesimal
import Langlands.Shimura.PEL.HarrisSignatureTorusWeyl
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner
import Langlands.Shimura.Unitary.SignatureDetOneLie
import Langlands.Algebra.EnvelopingPiCenter

/-! # Determinant-one exponential curves in the Harris signature product -/

noncomputable section

open Langlands.Algebra.LieEnvelopingEquiv LieAlgebra.SpecialLinear NormedSpace
open scoped LieAlgebra.Pi Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "rankAt" i => harrisPositiveRank n d i
local notation "G" => HarrisUnitaryGroup n I d
local notation "Su" i => signatureDetOne n (rankAt i)

/-- Include the determinant-one unitary group at one place, using the identity elsewhere. -/
def harrisSignatureDetOneInclusion (i : I) : (Su i) →* G :=
  (harrisSignatureProductEquiv n d).symm.toMonoidHom.comp
    ((MonoidHom.mulSingle (fun j => signatureUnitary n (rankAt j)) i).comp
      (signatureDetOne n (rankAt i)).subtype)

theorem continuous_harrisSignatureDetOneInclusion (i : I) :
    Continuous (harrisSignatureDetOneInclusion (n := n) d i) :=
  (harrisSignatureProductEquiv n d).symm.continuous.comp
    ((continuous_mulSingle i).comp continuous_subtype_val)

theorem harrisSignatureDetOneInclusion_matrices (i : I) (g : Su i) :
    (harrisSignatureDetOneInclusion d i g).val.val =
      Pi.mulSingle (M := fun _ => Mat) i g.val.val.val := by
  funext j
  change ((harrisSignatureProductEquiv n d).symm
    (Pi.mulSingle (M := fun k => signatureUnitary n (rankAt k)) i g.val)).val.val j = _
  rw [harrisSignatureProductEquiv_symm_matrix]
  by_cases h : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne h, OneMemClass.coe_one, Units.val_one]

/-- The matrix direction supported at `i` with the given traceless matrix there. -/
def harrisTracelessPlaceLieInclusion (n : ℕ) (i : I) :
    sl (Fin n) ℂ →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I :=
  harrisTracelessLieInclusion.comp (coordinateLieInclusion ℂ (sl (Fin n) ℂ) i)

theorem harrisTracelessPlaceLieInclusion_matrices (i : I) (X : sl (Fin n) ℂ) :
    (harrisTracelessPlaceLieInclusion n i X).matrices =
      Pi.single (M := fun _ => Mat) i X.val := by
  funext j
  change ((Pi.single (M := fun _ => sl (Fin n) ℂ) i X) j).val = _
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne h]
    rfl

theorem harrisTracelessPlaceLieInclusion_mem_realForm (i : I)
    (X : signatureDetOneLie n (rankAt i)) :
    harrisTracelessPlaceLieInclusion n i (signatureDetOneLieInclusion (rankAt i) X) ∈
      harrisUnitaryRealForm n I d := by
  change _ + harrisArchimedeanInvolution n I d
    (harrisTracelessPlaceLieInclusion n i _).matrices = 0
  rw [harrisTracelessPlaceLieInclusion_matrices]
  funext j
  change Pi.single (M := fun _ => Mat) i X.val j +
    signatureAdjoint n (rankAt j) (Pi.single (M := fun _ => Mat) i X.val j) = 0
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, X.property.1, add_neg_cancel]
  · rw [Pi.single_eq_of_ne h, map_zero, add_zero]

/-- The determinant-one exponential at a place gives the Harris exponential of the
included tangent direction. -/
theorem harrisSignatureDetOneInclusion_lieCurve (i : I)
    (X : signatureDetOneLie n (rankAt i)) (t : ℝ) :
    harrisSignatureDetOneInclusion d i (signatureDetOneLieCurve (rankAt i) X t) =
      harrisUnitaryExpCurve
        (harrisTracelessPlaceLieInclusion n i (signatureDetOneLieInclusion (rankAt i) X))
        (harrisTracelessPlaceLieInclusion_mem_realForm d i X) t := by
  apply Subtype.ext
  apply Units.ext
  funext j
  rw [show (harrisSignatureDetOneInclusion d i
    (signatureDetOneLieCurve (rankAt i) X t)).val.val j =
      Pi.mulSingle (M := fun _ => Mat) i
        (signatureDetOneLieCurve (rankAt i) X t).val.val.val j from
    congrFun (harrisSignatureDetOneInclusion_matrices d i _) j]
  change _ = exp (t •
    (harrisTracelessPlaceLieInclusion n i (signatureDetOneLieInclusion (rankAt i) X)).matrices j)
  rw [harrisTracelessPlaceLieInclusion_matrices, signatureDetOneLieInclusion_matrix]
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.single_eq_same, signatureDetOneLieCurve_matrix]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero, exp_zero]

end Langlands.Shimura.KottwitzReal
