import Langlands.Representation.RealReductive.TwistedWeylTorus

/-! # The real and compact twisted Weyl coefficients for `GL_n(ℂ)` -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

local notation "𝔭[" n "]" => LinearMap.ker
  (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

/-- The two Cartan blocks of the twisted Weyl operator on matrices. On a regular unitary
parameter, the full absolute characteristic coefficient factors as the compact absolute
coefficient times the positive determinant of the self-adjoint block. -/
def ComplexLefschetzWeylWeightsStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
    ∃ (A : (compactInvolution n).unitary → TwistedWeyl.compactLie n →ₗ[ℝ] TwistedWeyl.compactLie n)
      (D : (compactInvolution n).unitary → 𝔭[n] →ₗ[ℝ] 𝔭[n]),
      (∀ k X, (A k X : MatrixAlgebra n) = (X : MatrixAlgebra n) + σ.twistLinear k.val X) ∧
      (∀ k X, (D k X : MatrixAlgebra n) = (X : MatrixAlgebra n) + σ.twistLinear k.val X) ∧
      ∀ k, ClozelRealPlace.IsRegular (σ.twistedNorm k.val) →
        let d := Module.finrank ℝ (twistedCentralizerLie σ k.val)
        0 < (D k).det ∧ (D k).det = (D k⁻¹).det ∧
        |(LinearMap.id + σ.twistLinear k.val).charpoly.coeff d| =
          |(A k).charpoly.coeff d| * (D k).det

end Langlands.RealReductive
