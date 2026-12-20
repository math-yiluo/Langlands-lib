import Langlands.Endoscopy.LocalDuality.QuadraticPairing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The cocharacter and cocycle formulas for the real norm-one pairing -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open GroupScheme.TorusPointsTensorGalois Langlands.Algebra.SeparableTensor Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- The cyclic representative at complex conjugation is the evaluation of
an anti-invariant cocharacter on `−1`. -/
def HasRealNormValue (E : Type) [Field E] [Algebra ℝ E] [FiniteDimensional ℝ E]
    (ξ : fixedDual (torusAction ℝ ℂ (WeilGm.normOneCommGroupScheme (CommRingCat.of ℝ) E)))
    (c : NormOneH1 ℝ E ℂ) (v : ℂˣ) : Prop :=
  let T := WeilGm.normOneCommGroupScheme (CommRingCat.of ℝ) E
  ∃ x : cocharacterLattice (baseChanged ℝ ℂ T),
    torusAction ℝ ℂ T Complex.conjAe x = -x ∧ ξ.val (ofAdd x) = v ∧
    ∃ z : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (affinePoints T.toGrp (CommAlgCat.of ℝ ℂ)),
      IsLocallyConstant z.val ∧ Quotient.mk _ z = c.val ∧
      z.val Complex.conjAe =
        (coefficientEvaluation ℝ ℂ T (Additive.ofMul (-1 : ℂˣ) ⊗ₜ[ULift.{0} ℤ] x)).toMul

/-- In each embedding coordinate the value at conjugation of any cocycle
is real and nonzero. Its sign gives the pairing at the fixed point `−1`. -/
def RealQuadraticPairingStatement : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℝ E] [FiniteDimensional ℝ E] (h₂ : Module.finrank ℝ E = 2),
    let A := CommRingCat.of ℝ
    let R := CommAlgCat.of ℝ ℂ
    let T := WeilGm.normOneCommGroupScheme A E
    letI := T.comm
    let j := affinePointsTarget T.toGrp (WeilGm.normOneι A E) R
    (∃! χ, IsNormCharacter ℝ E ℂ χ) ∧
    ∀ (τ : E →ₐ[ℝ] ℂ) (χ : NormOneH1 ℝ E ℂ →* ℂˣ),
      let s := quadraticKappa ℝ E ℂ h₂ τ
      (IsNormCharacter ℝ E ℂ χ ↔ ∀ c v, χ c = v ↔ HasRealNormValue E s c v) ∧
      (IsNormCharacter ℝ E ℂ χ ↔
        ∀ (c : NormOneH1 ℝ E ℂ) (z : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (affinePoints T.toGrp R)),
          IsLocallyConstant z.val → Quotient.mk _ z = c.val →
          let u := WeilGm.affineUnitsEquiv A E R (j (z.val Complex.conjAe))
          ∃ r : ℝˣ, embeddingEvaluation ℝ E ℂ ((TensorProduct.comm ℝ E ℂ) u.val) τ = (r : ℝ) ∧
            χ c = if 0 < (r : ℝ) then 1 else -1)

end Langlands.Endoscopy.LocalDuality
