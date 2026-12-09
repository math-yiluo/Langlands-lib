import Langlands.Representation.Archimedean.GKModuleDensity
/-! # Schur's lemma for an irreducible admissible `(𝔤, K)`-module -/

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {dπ : L →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Every endomorphism commuting with both actions on an irreducible admissible
`(𝔤, K)`-module with finite compact orbits and continuous matrix coefficients is scalar. -/
theorem IsIrreducibleGKModule.exists_eq_algebraMap_of_commute
    (hirr : IsIrreducibleGKModule ρ dπ) (hadm : IsAdmissibleGKModule ρ)
    (hfin : ∀ v, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ k v))
    (T : Module.End ℂ V) (hK : ∀ k, Commute T (ρ k)) (hL : ∀ X, Commute T (dπ X)) :
    ∃ c : ℂ, T = algebraMap ℂ (Module.End ℂ V) c := by
  have h : GKModuleDensity.Hyp ρ dπ :=
    ⟨hirr, hadm, fun v =>
      ⟨FiniteVectors.orbitSpan ρ v, FiniteVectors.self_mem_orbitSpan ρ v, hfin v,
        (FiniteVectors.orbitSubrepresentation ρ v).apply_mem_toSubmodule⟩, hcont⟩
  obtain ⟨c, hc⟩ := GKModuleDensity.exists_eq_scalar h T
    (fun k v => LinearMap.congr_fun (hK k).eq v)
    (fun X v => LinearMap.congr_fun (hL X).eq v)
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  rw [Module.algebraMap_end_apply, hc v]

end Langlands.Archimedean
