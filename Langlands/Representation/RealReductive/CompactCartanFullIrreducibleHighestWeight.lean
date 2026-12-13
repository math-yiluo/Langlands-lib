import Langlands.Algebra.HarishChandra.CyclicLocalNilpotence
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # Irreducible quotients of cyclic full highest-weight modules -/

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type w} [LieRing L] [LieAlgebra ℂ L]
  {M : Type u} [AddCommGroup M] [Module ℂ M]

/-- Quotient Lie action transported to a larger carrier universe. -/
def uliftQuotientLieAction (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) (S : Submodule ℂ M)
    (hS : ∀ X, S ≤ S.comap (d X)) : L →ₗ⁅ℂ⁆ Module.End ℂ (ULift.{v} (M ⧸ S)) :=
  let e : (M ⧸ S) ≃ₗ[ℂ] ULift.{v} (M ⧸ S) := ULift.moduleEquiv.symm
  (e.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp (quotientLieAction d S hS)

theorem uliftQuotientLieAction_up_mk (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) (S : Submodule ℂ M)
    (hS : ∀ X, S ≤ S.comap (d X)) (X : L) (z : M) :
    uliftQuotientLieAction d S hS X (ULift.up (S.mkQ z)) = ULift.up.{v} (S.mkQ (d X z)) :=
  rfl

/-- A nonzero cyclic finite-dimensional Lie module has a simple quotient, with
surjective intertwiner and nonzero cyclic image of its generator. -/
theorem exists_simple_cyclicLieQuotient [FiniteDimensional ℂ M]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) {x : M} (hx₀ : x ≠ 0) (hcyc : cyclicLieSubmodule d x = ⊤) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (D : L →ₗ⁅ℂ⁆ Module.End ℂ V) (p : M →ₗ[ℂ] V),
      Function.Surjective p ∧ (∀ X z, p (d X z) = D X (p z)) ∧ p x ≠ 0 ∧
      cyclicLieSubmodule D (p x) = ⊤ ∧
      ∀ T : Submodule ℂ V, (∀ X z, z ∈ T → D X z ∈ T) → T = ⊥ ∨ T = ⊤ := by
  let A : Set (Submodule ℂ M) := {S | (∀ X, S ≤ S.comap (d X)) ∧ x ∉ S}
  have hA : A.Nonempty := ⟨⊥, fun _ => bot_le, by simpa using hx₀⟩
  obtain ⟨S, ⟨hS, hxS⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian ℂ M) A hA
  let V := ULift.{v} (M ⧸ S)
  let e : (M ⧸ S) ≃ₗ[ℂ] V := ULift.moduleEquiv.symm
  let p := e.toLinearMap.comp S.mkQ
  let D : L →ₗ⁅ℂ⁆ Module.End ℂ V := uliftQuotientLieAction d S hS
  have hp : Function.Surjective p := e.surjective.comp S.mkQ_surjective
  have hpD (X : L) (z : M) : p (d X z) = D X (p z) := rfl
  have hker (z : M) : p z = 0 ↔ z ∈ S := by
    change e (S.mkQ z) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact Submodule.Quotient.mk_eq_zero S
  have hirr (T : Submodule ℂ V) (hT : ∀ X z, z ∈ T → D X z ∈ T) : T = ⊥ ∨ T = ⊤ := by
    have hstable (X : L) : T.comap p ≤ (T.comap p).comap (d X) := by
      intro z hz
      change p (d X z) ∈ T
      rw [hpD]
      exact hT X _ hz
    by_cases h : x ∈ T.comap p
    · right
      have ht := cyclicLieSubmodule_le_of_stable d _ hstable h
      rw [hcyc] at ht
      refine top_unique fun y _ => ?_
      obtain ⟨z, rfl⟩ := hp y
      exact ht (Submodule.mem_top (x := z))
    · left
      have hs : S ≤ T.comap p := by
        intro z hz
        change p z ∈ T
        rw [(hker z).mpr hz]
        exact T.zero_mem
      have he := hs.eq_of_not_lt (hmax _ ⟨hstable, h⟩)
      refine bot_unique fun y hy => ?_
      obtain ⟨z, rfl⟩ := hp y
      exact (hker z).mpr (he.symm.le hy)
  have hpx : p x ≠ 0 := mt (hker x).mp hxS
  refine ⟨V, inferInstance, inferInstance, FiniteDimensional.of_surjective p hp, D, p,
    hp, hpD, hpx, ?_, hirr⟩
  exact (hirr _ (fun X _ => cyclicLieSubmodule_stable D (p x) X)).resolve_left
    ((Submodule.ne_bot_iff _).mpr ⟨p x, mem_cyclicLieSubmodule D (p x), hpx⟩)

end Langlands.Archimedean

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- A finite cyclic highest-weight module gives an irreducible one of the same
highest weight in the carrier universe for the fundamental series. -/
theorem exists_irreducible_fullHighestWeightModule
    {M : Type u} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M} {x : M} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hx₀ : x ≠ 0) (hx : x ∈ R.compactCartanHighestWeightSpace Δ d ν)
    (hcyc : cyclicLieSubmodule d x = ⊤) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (y : V), y ≠ 0 ∧
      y ∈ R.compactCartanHighestWeightSpace Δ D ν ∧ cyclicLieSubmodule D y = ⊤ ∧
      ∀ S : Submodule ℂ V, (∀ X z, z ∈ S → D X z ∈ S) → S = ⊥ ∨ S = ⊤ := by
  obtain ⟨V, _, _, _, D, p, _, hp, hpx, hgen, hirr⟩ :=
    exists_simple_cyclicLieQuotient.{u,v,u} d hx₀ hcyc
  refine ⟨V, inferInstance, inferInstance, inferInstance, D, p x, hpx, ?_, hgen, hirr⟩
  obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  refine R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩
  · intro T
    rw [← hp, R.mem_compactCartanWeightSpace.mp hw T, map_smul]
  · intro α hα Z hZ
    rw [← hp, hk α hα Z hZ, map_zero]

end Langlands.RealReductive.RealReductiveGroup
