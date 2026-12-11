import Langlands.Algebra.CentralSimpleScalarExtension
import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement
import Langlands.Automorphic.SplitSimpleAlgebraZetaContinuations
import Langlands.Representation.GodementJacquet.SimpleAlgebra.HaarContinuations
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationProof
import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitSimpleAlgebraGammaReductionProof

/-! # Local zeta continuations for the prescribed measures in a division zeta product -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.CentralSimple Langlands.Global Langlands.GodementJacquet.SimpleAlgebra
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.RankinSelberg

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A] (p : FinitePlace F)

local notation "K" => FiniteCompletion F p
local notation "B" => FiniteCompletion F p ⊗[F] A
local notation "D" => CompletionPadic.topologicalData p
local notation "n" => reducedDegree F A

private local instance algebraTop : TopologicalSpace B := moduleTopology K B
private local instance algebraBorel : MeasurableSpace B := placeBorel p

/-- Given the absolutely cuspidal data and the induction theorem at nonsplit places, every
fixed test and coefficient of a finite-place irreducible admissible model has direct and dual
rational continuations for the prescribed additive Haar measure. -/
def DivisionZetaPlaceContinuationsStatement : Prop :=
  have := ‹IsSimpleRing A›;
  have := ‹Algebra.IsCentral F A›;
  have := ‹FiniteDimensional F A›;
  NonsplitAbsolutelyCuspidalZetaDataStatement → IdempotentInductionZetaDataStatement →
  ∀ (ψ : UnitaryAdditiveCharacter K) (μ : Measure B), IsPlaceAddHaarMeasure p μ →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
    IsAdmissible π → π.IsIrreducible →
    ∀ φ : SchwartzBruhat B, ∀ f ∈ simpleCoefficients π, ∃ R Rd : RatFunc ℂ,
      HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n μ φ f R ∧
      HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n μ
        (simpleFourier ψ n μ φ) (fun x => f (Ring.inverse x)) Rd

set_option maxHeartbeats 1500000 in
/-- Apply the split analytic data or the nonsplit reduction, then transport the
continuations of the same test and coefficient to the given additive measure. -/
theorem divisionZetaPlaceContinuations : DivisionZetaPlaceContinuationsStatement F A p := by
  intro hA hB ψ μ hμ V _ _ π hπ hirr
  let : Algebra.IsCentral K B := isCentral_baseChange F A K
  let : IsSimpleRing B := isSimpleRing_baseChange F A K
  let : IsModuleTopology K B := ⟨rfl⟩
  let : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup K B
  let : BorelSpace B := ⟨rfl⟩
  let : ValuativeRel K := (D).valuativeRel
  let : IsNonarchimedeanLocalField K := (D).localField
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional K B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional K B
  let : μ.IsAddHaarMeasure := hμ
  have hdim : Module.finrank K B = n ^ 2 := by
    rw [Module.finrank_baseChange, finrank_eq_reducedDegree_mul_self F A, pow_two]
  have hdata : ∃ ν : Measure B, ν.IsAddHaarMeasure ∧
      ∀ φ : SchwartzBruhat B, ∀ f ∈ simpleCoefficients π, ∃ R Rd : RatFunc ℂ,
        HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n ν φ f R ∧
        HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n ν
          (simpleFourier ψ n ν φ) (fun x => f (Ring.inverse x)) Rd := by
    let L := CompletionPadic.padicField p
    by_cases hs : Nonempty (B ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    · obtain ⟨e⟩ := hs
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (reducedDegree_pos F A).ne'
      have hdegree : n = k + 1 := hk
      have e' : B ≃ₐ[K] Matrix (Fin (k + 1)) (Fin (k + 1)) K := hdegree ▸ e
      exact hdegree.symm ▸ SplitGamma.splitSimpleAlgebraZetaContinuations
        (CompletionPadic.residuePrime p) L D k B e' ψ V π hπ hirr
    · obtain ⟨_, _, ν, hν, hv⟩ := Reduction.zetaData_of_premises hA hB idempotentParabolicSubrepresentation
        (CompletionPadic.residuePrime p) L D n B inferInstance inferInstance hdim
        ⟨fun e => hs ⟨e⟩⟩ ψ V π hπ hirr
      exact ⟨ν, hν, fun φ f hf => by
        obtain ⟨R, Rd, hR, hRd, _⟩ := hv φ f hf
        exact ⟨R, Rd, hR, hRd⟩⟩
  obtain ⟨ν, hν, hv⟩ := hdata
  let : ν.IsAddHaarMeasure := hν
  intro φ f hf
  obtain ⟨R, Rd, hR, hRd⟩ := hv φ f hf
  obtain ⟨a, _, _, hRa, hRda⟩ :=
    exists_shiftedSimpleZetaValues_of_addHaar ψ ν μ (φ : B → ℂ) f hR hRd
  exact ⟨_, _, hRa, hRda⟩

end Langlands.Automorphic.DivisionHeckeClass
