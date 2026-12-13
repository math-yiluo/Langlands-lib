import Langlands.Representation.Jacquet.SemisimpleDensity
import Mathlib.LinearAlgebra.Pi

/-! # A density argument using a separating functional -/

noncomputable section

namespace Langlands.Jacquet

open scoped MonoidAlgebra
open Submodule

universe uK uG uV uI

variable {K : Type uK} [Field K] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (U : Subgroup G) (ℓ : V →ₗ[K] K)

private theorem kill_relations (hU : ∀ (u : U) (v : V), ℓ (ρ u v) = ℓ v)
    (f : Module.End K[G] ρ.asModule) (z : ρ.asModule)
    (hz : ρ.asModuleEquiv z ∈ Localization.relations ρ U 1) :
    ℓ (ρ.asModuleEquiv (f z)) = 0 := by
  let L := ℓ.comp (ρ.asModuleEquiv.toLinearMap.comp
    ((f.restrictScalars K).comp ρ.asModuleEquiv.symm.toLinearMap))
  have h : Localization.relations ρ U 1 ≤ LinearMap.ker L := by
    apply (Localization.relations_le_ker_iff ..).mpr
    intro u v
    change ℓ (ρ.asModuleEquiv (f (ρ.asModuleEquiv.symm (ρ u v)))) = (1 : K) • _
    rw [ρ.asModuleEquiv_symm_map_rho, map_smul, ρ.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of, hU, one_smul]
    rfl
  exact h hz

private theorem kill_tuple {ι : Type uI} [Finite ι]
    (hU : ∀ (u : U) (v : V), ℓ (ρ u v) = ℓ v)
    (f : (ι → ρ.asModule) →ₗ[K[G]] ρ.asModule) (z : ι → ρ.asModule)
    (hz : ∀ i, ρ.asModuleEquiv (z i) ∈ Localization.relations ρ U 1) :
    ℓ (ρ.asModuleEquiv (f z)) = 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [← Finset.univ_sum_single z, map_sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => kill_relations ρ U ℓ hU
    (f.comp (LinearMap.single (R := K[G]) (φ := fun _ : ι => ρ.asModule) i)) (z i) (hz i)

/-- A single group algebra element interpolates the tuple, by projecting
onto its cyclic submodule and testing the complementary projection. -/
theorem semisimpleDensity : SemisimpleDensity.{uK,uG,uV,uI} := by
  classical
  intro K _ G _ V _ _ ρ U ℓ hsem hU hsep ι _ x y h
  let : IsSemisimpleModule K[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hsem
  let X : ι → ρ.asModule := fun i => ρ.asModuleEquiv.symm (x i)
  let Y : ι → ρ.asModule := fun i => ρ.asModuleEquiv.symm (y i)
  let S := K[G] ∙ X
  obtain ⟨C, hC⟩ := exists_isCompl S
  let p := S.projection C hC
  have hp : p X = X := projection_apply_of_mem_left hC (mem_span_singleton_self _)
  have he : Y - p Y = 0 := by
    funext j
    apply ρ.asModuleEquiv.injective
    rw [Pi.zero_apply, map_zero]
    apply hsep
    intro g
    obtain ⟨c, hc⟩ := h g
    let f : (ι → ρ.asModule) →ₗ[K[G]] ρ.asModule :=
      (LinearMap.proj j).comp (LinearMap.id - p)
    have hf : f X = 0 := by
      change (X - p X) j = 0
      rw [hp, sub_self, Pi.zero_apply]
    have hz := kill_tuple ρ U ℓ hU f (MonoidAlgebra.of K G g • Y - c • X) (by
      intro i
      rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, map_sub, ρ.asModuleEquiv_map_smul,
        ρ.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      exact hc i)
    rw [map_sub, map_smul, map_smul, hf, smul_zero, sub_zero, ρ.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of] at hz
    exact hz
  have hY : Y ∈ S := (sub_eq_zero.mp he).symm ▸ projection_apply_mem hC Y
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hY
  refine ⟨c, fun i => ?_⟩
  exact congrArg ρ.asModuleEquiv (congrFun hc i)

end Langlands.Jacquet
