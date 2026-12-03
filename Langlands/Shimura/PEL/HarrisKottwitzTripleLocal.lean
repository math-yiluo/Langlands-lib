import Langlands.Shimura.PEL.HarrisKottwitzTriples
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum

/-! # The unramified test datum in the elliptic triple index -/

noncomputable section

open NumberField
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal

set_option autoImplicit false

universe u

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} [Fact p.Prime] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local notation "σ" => D.toSecondKindInvolution.rationalInvolution

local instance (M : PadicField.{u} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- Localize the elliptic triple index at the actual Frobenius extension of the
test function. It uses the same choice of geometric embedding as the chart. -/
abbrev frobeniusEllipticClasses (T : TestDatum.{0, 0, 0, u} c θ nfun j) :=
  KottwitzTriple.EllipticClasses (D := D) (p := p)
    (T.extension.frobenius.restrictScalars ℚ) (localDegree p θ nfun * j)
    (T.extension.embedding.restrictScalars ℚ)

omit [IsScalarTower E K A] in
/-- The norm condition in the point count uses the same ordered product as the
local norm condition in the spherical base-change datum. -/
theorem norm_eq_testDatum_norm (T : TestDatum.{0, 0, 0, u} c θ nfun j)
    (t : KottwitzTriple D p T.extension.field.Carrier) :
    t.norm (T.extension.frobenius.restrictScalars ℚ) (localDegree p θ nfun * j) =
      T.norm t.delta := by
  let τ := T.extension.frobenius.restrictScalars ℚ
  have hiterate (k : ℕ) : T.twist^[k] t.delta = (σ).pointsEquiv (τ ^ k) t.delta := by
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, AlgebraInvolution.pointsEquiv_apply]
      change t.delta = (σ).pointsMap (AlgHom.id ℚ _) t.delta
      rw [AlgebraInvolution.pointsMap_id]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (σ).pointsMap_apply_apply (τ ^ k).toAlgHom τ.toAlgHom t.delta
  simp only [KottwitzTriple.norm, TestDatum.norm, hiterate, τ]

end Langlands.Shimura.PEL.KottwitzPointCount
