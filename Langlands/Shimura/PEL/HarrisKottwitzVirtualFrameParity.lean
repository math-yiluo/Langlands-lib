import Langlands.Shimura.PEL.HarrisKottwitzVirtualBettiOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMOrderParity

/-! # Frobenius parity in the joint field basis -/
noncomputable section
open NumberField IsLocalRing AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
open Langlands.AbelianScheme Langlands.Global
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Evaluation determinant on a family in the field and a basis of the dualized space. -/
def CrystalPeriod.frameDet {I J M F S : Type} [Fintype I] [DecidableEq I] [Field J]
    [CharZero J] [CommRing M] [Field F] [Algebra J F] [AddCommGroup S] [Module F S]
    (alg : Algebra ℚ M) (b : I → M) (v : Basis I F S)
    (ξ : (J ⊗[ℚ] M) →ₗ[J] Module.Dual F S) : F :=
  (Matrix.of fun i j => ξ (1 ⊗ₜ[ℚ] b i) (v j)).det

namespace WittQuadratic
open KottwitzLocal KottwitzDual KottwitzUnramified CrystalPeriod VirtualForms
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra K M] [Module.Finite K M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ₀) (T : VirtualCMModel θ r g)
    [Algebra (ResidueField T.trait.R) k] (Δ : VirtualDieudonne p k)
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "W" => WittVector p k
local notation "ι" => algebraMap W (FractionRing W)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "B" => T.geometric k
local notation "N" => Δ.realization.obj ((B).pDivisibleGroup p)
local notation "f" => Q.generatorAction (K := K) T Δ

local notation "F" => FractionRing (WittVector p k)
local notation "σ'" => WittVector.FractionRing.frobenius p k
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective
variable [Algebra L M] {J : Type} [Field J] [CharZero J] (alg : Algebra ℚ M)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
    [Algebra J (FractionRing (WittVector p k))] [IsScalarTower L K M]
    [IsAlgClosed k]
local notation "S" => (N).RationalSpace
local notation "i" => algebraMap J F
local notation "ord" => wittOrder p k
local notation "splitHere" => frobeniusPerm L p θ.toRingHom τ₀ = τ₀

/-- For a separating frame compatible with the field action and returned Frobenius,
compute the real parity test from evaluation in the joint field basis. -/
theorem frame_parity (ξ : (J ⊗[ℚ] M) →ₗ[J] Module.Dual F S)
    (hact : ∀ a z y, ξ (z * (1 ⊗ₜ[ℚ] a)) y =
      ξ z (Δ.pull p k (B) (B) (T.geometricAction k a).asHom y))
    (hs : ∀ y, (∀ m, ξ (1 ⊗ₜ[ℚ] m) y = 0) → y = 0)
    (h : algebraMap (ResidueField T.trait.R) k = C.traitResidue T.trait)
    (z : J ⊗[ℚ] M) (hf : ∀ m (x : S), ξ (z * (1 ⊗ₜ[ℚ] m)) ((N).rationalFrobenius x) =
      σ' (ξ (1 ⊗ₜ[ℚ] m) x)) (nfun : (K →+* ℂ) → ℕ) (pair : ℤ)
    (hr : let oz := ord (componentNormOver alg (i) Q.embedding z)
          let H := ∑ τ, (nfun (Φ τ) : ℤ)
          (splitHere → oz = -H) ∧ (¬splitHere → Even (oz + H + pair))) :
    ∃ v : Basis (I ⊕ I) W (N).X,
      let e := frameDet alg (jointFieldBasis b Q) (v.baseChange F) ξ
      e ≠ 0 ∧ (RealParity (Φ) nfun T.Φ ↔ splitHere ∨ Even (ord e + pair)) := by
  have ht (z : J ⊗[ℚ] M) (y : S) : ξ (z * (1 ⊗ₜ[ℚ] algebraMap L M Q.x)) y =
      ξ z ((f).baseChange F y) := by
    rw [hact, IsScalarTower.algebraMap_apply L K M, Q.pull_generator (K := K) T Δ]
  let D := Q.cmEvaluation (N) (f) alg ξ ht hs
  have hF := Q.cmEvaluation_frobenius (N) (f) alg ξ ht hs z hf
  obtain ⟨v, hv⟩ := Q.evaluation_parity E T Δ alg b (i) D h z hF nfun pair hr
  have he : frameDet alg (jointFieldBasis b Q) (v.baseChange F) ξ =
      Q.cmEvaluationDet T Δ alg b (i) D v := by
    unfold frameDet cmEvaluationDet
    apply congrArg Matrix.det
    ext a j
    rw [Matrix.of_apply, Basis.baseChange_apply, jointFieldBasis_apply]
    rfl
  refine ⟨v, ?_⟩
  dsimp only
  rw [he]
  exact hv

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
