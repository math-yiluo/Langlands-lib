import Langlands.Representation.RealReductive.Bridge.HarrisNormOneHermitianGradingStatement
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal

/-! # The norm-one Harish-Chandra pair in Harris coordinates -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "Q" => harrisUnitaryStabilizerPair n I C.distinguished

variable [Module.Finite ℚ A]

/-- Inclusion of the real norm-one Lie algebra followed by the inverse graph map. -/
def harrisNormOneRealDirection : (S).lieAlgebra →ₗ⁅ℝ⁆ D.realLieAlgebra :=
  (harrisSimilitudeRealLieEquiv D C).symm.toLieHom.comp
    ((R).zeroLieInclusion (isInnerType_harrisSimilitude D C))

omit [Module.Finite ℚ A] in
/-- The norm-one realization and the matrix Harish-Chandra pair have corresponding
compact groups, compact Lie subalgebras, and adjoint actions. On real directions the
Lie inclusion and the exponential agree with the original similitude coordinates. -/
def HarrisNormOnePairStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ e : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ (I → Matrix (Fin n) (Fin n) ℂ),
    (∀ (z : ℂ) (X : (S).lieAlgebra),
      e (z ⊗ₜ[ℝ] X) = z • harrisAmbientMatrices D C X) →
    (∀ g X, e ((S).complexAdjoint g X) =
      pointMatrices D C g.val * e X * pointMatrices D C g⁻¹.val) →
    (∀ X, X ∈ (S).kAlgebra ↔
      e X C.distinguished * signatureMatrix n (n - 1) =
        signatureMatrix n (n - 1) * e X C.distinguished) →
    (∀ X : (S).lieAlgebra, SimilitudeAmbient.snd (X : SimilitudeAmbient A) = 0) →
    ∃ (eK : (S).maximalCompact ≃* harrisUnitaryCompact n I C.distinguished)
      (eL : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I),
      (∀ k, ((harrisNormOnePairInclusion D C).groupHom (eK k)).val = k.val.val) ∧
      (∀ X, (eL X).matrices = e X) ∧
      (∀ X, X ∈ (S).kAlgebra ↔ eL X ∈ (Q).kAlgebra) ∧
      (∀ k X, eL ((S).harishChandraPair.ad k X) = (Q).ad (eK k) (eL X)) ∧
      (∀ X : (S).lieAlgebra, normOneLieInclusion D C (eL ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        (1 : ℂ) ⊗ₜ[ℝ] harrisNormOneRealDirection D C X) ∧
      (∀ X : (S).lieAlgebra, ((S).exp X).val = D.pointsExp C (harrisNormOneRealDirection D C X))

end Langlands.RealReductive.Bridge
