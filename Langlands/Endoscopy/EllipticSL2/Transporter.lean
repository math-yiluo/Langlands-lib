import Langlands.Endoscopy.EllipticSL2.Matrix
import Langlands.Endoscopy.LocalDuality.NormBoundary
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Comparing the geometric SL₂ transporter with a rational GL₂ transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MatrixGroups TensorProduct QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme LocalDuality TwistedConjugacy

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The class of the left cocycle of `h` in the actual norm-one torus,
using the matrix convention on its geometric tensor units. -/
def IsTransporterClass (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    (d : F) [Fact (¬ IsSquare d)] (h : SL(2, K)) (c : NormOneH1 F (Extension d) K) : Prop :=
  let A := CommRingCat.of F
  let R := CommAlgCat.of F K
  let T := WeilGm.normOne A (Extension d)
  let j := affinePointsTarget T (WeilGm.normOneι A (Extension d)) R
  ∃ z : Cocycle (K ≃ₐ[F] K) (affinePoints T R), IsLocallyConstant z.val ∧
    Quotient.mk _ z = c.val ∧ ∀ σ : K ≃ₐ[F] K,
      let M := (h⁻¹ * Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom h).val
      M 1 1 = M 0 0 ∧ M 1 0 = algebraMap F K d * M 0 1 ∧
      (WeilGm.affineUnitsEquiv A (Extension d) R (j (z.val σ))).val =
        (1 : Extension d) ⊗ₜ[F] M 0 0 + (ω : Extension d) ⊗ₜ[F] M 0 1

/-- The invariant of a rational element in the geometric orbit is exactly
the norm boundary. Both determinant directions are recorded. -/
def TransporterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    (d : F) [Fact (¬ IsSquare d)] (z : Torus d), z.val.val.im ≠ 0 →
    let baseMatrix := embed d z
    let i := Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap F K)
    let fibre := {δ : SL(2, F) // δ.val.trace = baseMatrix.val.trace}
    ∃ inv : fibre → NormOneH1 F (Extension d) K, Function.Surjective inv ∧
      (∀ δ δ' : fibre, inv δ = inv δ' ↔ IsConj δ.val δ'.val) ∧
      (∀ δ : fibre, ∀ h : SL(2, K), h * i baseMatrix * h⁻¹ = i δ.val →
        ∀ c, IsTransporterClass F K d h c ↔ c = inv δ) ∧
      (∀ δ : fibre, ∀ g : Matrix.GeneralLinearGroup (Fin 2) F,
        g * Matrix.SpecialLinearGroup.toGL baseMatrix * g⁻¹ = Matrix.SpecialLinearGroup.toGL δ.val →
        let t := Matrix.GeneralLinearGroup.det g
        IsNormBoundary F (Extension d) K t⁻¹ (inv δ) ∧
        IsNormBoundary F (Extension d) K t (inv δ))

end Langlands.Endoscopy.EllipticSL2
