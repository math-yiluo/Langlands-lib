import Langlands.Endoscopy.Tempered.ClassicalTateStatement
import Langlands.Endoscopy.Outer.PinnedPhaseStatement

/-! # The two eigenspaces of the classical torus action in Appendix D.5 -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian CartanLines Module

namespace TorusAction

/-- The nontrivial automorphism acts by inversion on the final orthogonal coordinate. -/
def orthogonal (m : ℕ) : End ℂ ((Fin m → ℂ) × ℂ) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Inversion and reversal on the diagonal characters of a unitary group. -/
def unitary (n : ℕ) : End ℂ (Fin n → ℂ) where
  toFun x i := -x i.rev
  map_add' x y := by ext i; simp [add_comm]
  map_smul' c x := by ext i; simp

end TorusAction

/-- Coordinate actions on the complexified character space. Descent uses the
quadratic character of `C.a`, including its possibly trivial specialization. -/
inductive TorusAction {F : Type} [Field F] :
    CartanLines F → ∀ {W : Type} [AddCommGroup W] [Module ℂ W], End ℂ W → Prop where
  | split (n : ℕ) : TorusAction (CartanLines.split n) (LinearMap.id : End ℂ (Fin n → ℂ))
  | even (m : ℕ) (a : Fˣ) : TorusAction (evenSO m a) (TorusAction.orthogonal m)
  | unitaryPair (n : ℕ) (a : Fˣ) : TorusAction (CartanLines.unitary n a) (TorusAction.unitary n)
  | transport {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
      {C : CartanLines F} {σ : End ℂ W} (e : W ≃ₗ[ℂ] U) (h : TorusAction C σ) :
      TorusAction C (e.conj σ)

/-- The central Tate product computed on the two eigenspaces of the involution. -/
def spectralTate {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
    (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : SelfDualHaar T ψ) (a : F.Carrierˣ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : End ℂ W) : ℂ :=
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  let ε := fun b : F.Carrierˣ => langlandsEpsilonAtSelfDual T (hilbertQuasicharacter b) ψ μ (1 / 2)
  ε 1 ^ finrank ℂ (End.eigenspace σ 1) * ε a ^ finrank ℂ (End.eigenspace σ (-1))

/-- Keep the splitting, root and pairing factors and remove the epsilon multiplier. -/
def splittingWeight {Q G : Type} (Δ : Outer.WhittakerFactors Q G) (t : Q) (δ : G) : ℂ :=
  ({ Δ with epsilon := 1 } : Outer.WhittakerFactors Q G).weight t δ

/-- The spectral multiplicities for the classical torus coordinates and the
Whittaker comparison in either product convention on a related pair. -/
def TorusSpectrumStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ)
      (C : CartanLines F.Carrier) {W : Type} [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] (σ : End ℂ W), TorusAction C σ →
    Function.Involutive σ ∧ finrank ℂ (End.eigenspace σ 1) = C.trivial ∧
      finrank ℂ (End.eigenspace σ (-1)) = C.quadratic + C.middle ∧
      spectralTate T ψ μ C.a σ = tateProduct T ψ μ C ∧
    ∀ (C₁ C₂ : CartanLines F.Carrier) {W₁ W₂ : Type}
      [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (σ₁ : End ℂ W₁) (σ₂ : End ℂ W₂), TorusAction C₁ σ₁ → TorusAction C₂ σ₂ →
    ∀ {Q G : Type} (Δ : Outer.WhittakerFactors Q G),
      (Δ.epsilon : ℂ) = spectralTate T ψ μ C.a σ /
        (spectralTate T ψ μ C₁.a σ₁ * spectralTate T ψ μ C₂.a σ₂) →
    ∀ (t : Q) (δ : G), splittingWeight Δ t δ ≠ 0 ∧
      Δ.weight t δ = tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂) *
        splittingWeight Δ t δ

end Langlands.Endoscopy.Tempered
