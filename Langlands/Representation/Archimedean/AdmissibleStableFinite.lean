import Langlands.Representation.KFiniteDual

/-!
# Finite-dimensional stable subspaces in admissible representations

For an admissible representation `ρ` of a topological group `K` on a complex vector space, in
which every vector is `K`-finite with continuous matrix coefficients, every vector lies in a
finite-dimensional subspace that is stable under any given linear operator commuting with `ρ`.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

universe uK uV

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

/-- The inclusion of a finite-dimensional subrepresentation `S`, read in the coordinates of the
chosen basis of `S`, as an intertwiner from the matrix representation `KFiniteDual.subMatrix S`
to `ρ`. -/
def subInclusion (S : Subrepresentation ρ) [FiniteDimensional ℂ S.toSubmodule] :
    gkIntertwiners ρ (Module.finrank ℂ S.toSubmodule) (KFiniteDual.subMatrix S) :=
  ⟨S.toSubmodule.subtype ∘ₗ (Module.finBasis ℂ S.toSubmodule).equivFun.symm.toLinearMap,
    fun k x => by
      change ((Module.finBasis ℂ S.toSubmodule).equivFun.symm (KFiniteDual.coordRep S k x) : V) =
        ρ k ((Module.finBasis ℂ S.toSubmodule).equivFun.symm x : V)
      rw [KFiniteDual.equivFun_symm_coordRep]
      rfl⟩

omit [TopologicalSpace K] in
theorem subInclusion_apply (S : Subrepresentation ρ) [FiniteDimensional ℂ S.toSubmodule]
    (s : S.toSubmodule) :
    (subInclusion S : (Fin (Module.finrank ℂ S.toSubmodule) → ℂ) →ₗ[ℂ] V)
      ((Module.finBasis ℂ S.toSubmodule).equivFun s) = s := by
  change ((Module.finBasis ℂ S.toSubmodule).equivFun.symm
    ((Module.finBasis ℂ S.toSubmodule).equivFun s) : V) = s
  rw [LinearEquiv.symm_apply_apply]

variable (ρ) in
/-- **Finite-dimensional stable subspaces.** Let `ρ` be an admissible representation of `K`
(`IsAdmissibleGKModule`) in which every vector is `K`-finite and every matrix coefficient
`k ↦ ℓ (ρ k w)` is continuous. If `T` commutes with every `ρ k`, then every vector lies in a
finite-dimensional `T`-stable subspace. -/
theorem exists_finiteDimensional_stable_of_admissible
    (hadm : IsAdmissibleGKModule ρ)
    (hfin : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ k v))
    (T : Module.End ℂ V) (hT : ∀ k, T * ρ k = ρ k * T) (v : V) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧ ∀ u ∈ U, T u ∈ U := by
  classical
  let S := FiniteVectors.orbitSubrepresentation ρ v
  have : FiniteDimensional ℂ S.toSubmodule := hfin v
  let H := gkIntertwiners ρ (Module.finrank ℂ S.toSubmodule) (KFiniteDual.subMatrix S)
  have : FiniteDimensional ℂ H := hadm _ _ (KFiniteDual.continuous_subMatrix hcont S)
  have hTH : ∀ Φ ∈ H, T ∘ₗ Φ ∈ H := by
    intro Φ hΦ k x
    have h := congrArg (fun A : Module.End ℂ V => A (Φ x)) (hT k)
    simp only [Module.End.mul_apply] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ k x, h]
  refine ⟨LinearMap.range (KFiniteDual.evalSum H), inferInstance, ?_, ?_⟩
  · have h := KFiniteDual.apply_mem_range_evalSum H (subInclusion S).2
      ((Module.finBasis ℂ S.toSubmodule).equivFun ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩)
    rwa [subInclusion_apply] at h
  · rintro _ ⟨f, rfl⟩
    have hsum : KFiniteDual.evalSum H f = ∑ i, (f i : (Fin _ → ℂ) →ₗ[ℂ] V)
        (fun j => if i = j then (1 : ℂ) else 0) := by
      simp [KFiniteDual.evalSum]
    rw [hsum, map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      KFiniteDual.apply_mem_range_evalSum H (hTH _ (f i).2) _

end Langlands.Archimedean
