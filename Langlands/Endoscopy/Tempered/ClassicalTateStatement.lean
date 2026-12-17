import Langlands.Endoscopy.Tempered.ClassicalWeilStatement
import Langlands.LocalFactor.Abelian.QuadraticEpsilonStatement
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # The classical Fourier transfer factor and central Tate factors -/

noncomputable section
namespace Langlands
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian

/-- The character `x ↦ (a,x)` with values in complex units. Continuity at one
    follows from the open subgroup of squares. -/
def LocalClassField.hilbertQuasicharacter {F : Type} [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a : Fˣ) :
    Quasicharacter F :=
  let f := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (hilbertSymbol F a)
  { f with
    continuous_toFun := by
      apply continuous_of_continuousAt_one f
      have h := GaloisCohomology.Local.isOpen_range_powMonoidHom (K := F) (n := 2) (by norm_num)
      apply (show ContinuousAt (fun _ : Fˣ => f 1) 1 from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [h.mem_nhds (one_mem _)] with x hx
      obtain ⟨y, rfl⟩ := hx
      change f (y ^ 2) = f 1
      simp [f, hilbertSymbol_sq_right] }

namespace Endoscopy.Tempered
open CartanLines

/-- Central Tate factors on the trivial and quadratic constituents of the
    character lattice. A middle line carries the same character as an `a` line. -/
def CartanLines.tateProduct {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
    (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : SelfDualHaar T ψ) (C : CartanLines F.Carrier) : ℂ :=
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  let ε := fun b : F.Carrierˣ => langlandsEpsilonAtSelfDual T (hilbertQuasicharacter b) ψ μ (1 / 2)
  ε 1 ^ C.trivial * ε C.a ^ (C.quadratic + C.middle)

/-- D.5 on the supplied diagonal presentations, with the actual central
    epsilon factors and the common self-dual Haar measure. -/
def ClassicalTateStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ),
    (∀ C : CartanLines F.Carrier, tateProduct T ψ μ C = epsilonProduct ψ C) ∧
    ∀ (C C₁ C₂ : CartanLines F.Carrier), Endoscopic C C₁ C₂ →
    ∀ (h h₁ h₂ : ℕ) {V V' : Type}
    [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V] [TopologicalSpace V]
    [IsModuleTopology F.Carrier V]
    [AddCommGroup V'] [Module F.Carrier V'] [FiniteDimensional F.Carrier V'] [TopologicalSpace V']
    [IsModuleTopology F.Carrier V']
    (β : LinearMap.BilinForm F.Carrier V) (β' : LinearMap.BilinForm F.Carrier V')
    (e : V ≃ₜ+ (C.Coord h → F.Carrier)) (e' : V' ≃ₜ+ ((C₁.Coord h₁ ⊕ C₂.Coord h₂) → F.Carrier)),
    (∀ x, β x x / 2 = ∑ i, (C.weights h i : F.Carrier) * e x i ^ 2) →
    (∀ x, β' x x / 2 = ∑ i, (Sum.elim (C₁.weights h₁) (C₂.weights h₂) i : F.Carrierˣ).val *
      e' x i ^ 2) →
    fourierTransferFactor ψ β β' *
      (tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂)) = 1

end Endoscopy.Tempered
end Langlands
