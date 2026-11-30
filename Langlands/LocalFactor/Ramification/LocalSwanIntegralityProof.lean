import Langlands.LocalFactor.Ramification.LocalSwanIntegralityStatement
import Langlands.LocalFactor.Ramification.RingConductorIntegrality

/-!
# Integrality of the Swan conductor of finite inertia over a local field: proof

This module proves `Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement`. The
inertia Swan expression `inertiaSwanConductor (localTopologicalData K L) K ρ` is the Swan
expression `Ramification.swanConductor` of the inertia group acting on the integer ring of `L`.
That ring is a discrete valuation ring with finite residue field, and the inertia group is a
finite group acting faithfully on it, so
`Ramification.exists_nat_swanConductor_of_isDiscreteValuationRing` applies.
-/

noncomputable section

namespace Langlands.Ramification.Local

universe u₀ uK uL uV

section Supplied

variable {K₀ : Type u₀} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  {L : Type uL} [Field L] [Algebra K₀ L]
  (T : LocalField.TopologicalData K₀ L) (K : Type uK) [Field K] [Algebra K₀ K]
  [Algebra K L] [IsScalarTower K₀ K L]

/-- The inertia group acts faithfully on the integer ring of a local-field realization: an
automorphism of `L` is determined by its values on the integers, of which `L` is the fraction
field. -/
theorem inertiaIntegerAction_faithfulSMul :
    letI := inertiaIntegerAction T K
    FaithfulSMul (inertia T K) T.Integers := by
  let := inertiaIntegerAction T K
  let := T.valuativeRel
  have : IsFractionRing T.Integers L :=
    inferInstanceAs (IsFractionRing (ValuativeRel.valuation L).valuationSubring L)
  refine ⟨fun {σ τ} h => Subtype.ext ?_⟩
  have heq : (σ : L ≃ₐ[K] L).toRingHom = (τ : L ≃ₐ[K] L).toRingHom :=
    IsFractionRing.ringHom_ext (A := T.Integers) (fun x =>
      congrArg (fun y : T.Integers => (y : L)) (h x))
  exact AlgEquiv.ext fun x => RingHom.congr_fun heq x

end Supplied

/-- **The Swan conductor of finite inertia is a natural number** (Serre, *Local Fields*, VI §2,
Theorem 1 and Corollary 1′), over every nonarchimedean local field. -/
theorem finiteInertiaSwanIntegrality :
    FiniteInertiaSwanIntegralityStatement.{uK, uL, uV} := by
  intro K _ _ _ _ L _ _ _ V _ _ _ ρ
  let T := localTopologicalData K L
  let := inertiaIntegerAction T K
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have : IsDiscreteValuationRing T.Integers := inferInstance
  have : Finite T.ResidueField :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (ValuativeRel.valuation L).integer))
  have := inertiaIntegerAction_faithfulSMul T K
  have : Finite (inertia T K) := by
    have : Finite (L ≃ₐ[K] L) := inferInstance
    infer_instance
  change ∃ s : ℕ, Ramification.swanConductor T.Integers (inertia T K) ρ = s
  exact exists_nat_swanConductor_of_isDiscreteValuationRing ρ

end Langlands.Ramification.Local
