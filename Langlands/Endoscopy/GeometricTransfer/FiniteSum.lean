import Langlands.Endoscopy.GeometricTransfer.FiniteOrbits

/-! # Transfer on distributions with finite rational orbit support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters

open GeometricTransfer Langlands.GroupScheme Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Z : LocalFamily.{u,w} F}
    {T : Type z} [TopologicalSpace T] (P : Z.GeometricParameters T)

/-- Finiteness is imposed downstairs. The target parameter is required to be
invariant on all rational points, including singular points. -/
structure OrbitConditions : Prop where
  sourceFinite : ∀ c, FiniteOrbits (rationalTwist Z.X.α) (P.source.value ⁻¹' {c})
  targetFinite : ∀ e c, FiniteOrbits (rationalTwist (Z.upper e).θ)
    ((P.stable (Z.top e)).value ⁻¹' {c})
  targetInvariant : ∀ e g y, (P.stable (Z.top e)).value ((rationalTwist (Z.upper e).θ).conj g y) =
    (P.stable (Z.top e)).value y

variable [CharZero F] [T2Space T] [ZeroDimensionalSpace T] (laws : DescentLaws.{u})
    {L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L)

include hL in
theorem sum_with_support [Fintype Z.Ell] (inj : Function.Injective L)
    (hf : ∀ e c, FiniteOrbits (rationalTwist (Z.upper e).θ) ((P.stable (Z.top e)).value ⁻¹' {c}))
    (δ : sourceGeom Z.X) :
    ∃ S : Set T, S.Finite ∧ δ.val ∈ P.chart.sourceCuts.supported S ∧
      ∃ family : ∀ e, stableGeom (Z.upper e),
        (∀ e, (family e).val ∈ (P.chart.stableCuts e).supported S) ∧
        δ.val = ∑ e : Z.Ell, ((LinearMap.proj e).comp L).dualMap (family e).val := by
  obtain ⟨S, hS, hδ⟩ := sourceGeom_support Z.X P.source δ.property
  obtain ⟨family, he⟩ := P.chart.transferSum_surjective laws hS hL inj ⟨δ.val, hδ⟩
  have ht (e : Z.Ell) : (family e).val ∈ stableGeom (Z.upper e) :=
    stable_supported_le (Z.upper e) (P.stable (Z.top e))
      (finiteOrbits_preimage _ hS (fun c _ => hf e c)) (family e).property
  refine ⟨S, hS, hδ, fun e => ⟨(family e).val, ht e⟩, fun e => (family e).property, ?_⟩
  exact (congrArg Subtype.val he).symm.trans
    (P.chart.sourceCuts.sumTranspose_apply P.chart.stableCuts _
      (P.chart.transfer_respects laws hL) hS family)

include hL in
theorem transfer_mem (ho : P.OrbitConditions) (e : Z.Ell)
    {δ : Dist (Z.upper e).tests} (hδ : δ ∈ stableGeom (Z.upper e)) :
    ((LinearMap.proj e).comp L).dualMap δ ∈ sourceGeom Z.X := by
  obtain ⟨S, hS, hs⟩ := geom_has_finite_support (rationalTwist (Z.upper e).θ)
    (Z.upper e).E.project (P.chart.stableCuts e) (P.stable (Z.top e)).value
    (fun _ => rfl) (ho.targetInvariant e) hδ
  have h := (P.chart.sourceCuts.transpose (P.chart.stableCuts e) hS _
    (P.chart.transfer_respects laws hL e) ⟨δ, hs⟩).property
  exact supported_le_geom (rationalTwist Z.X.α) id P.chart.sourceCuts P.source.value
    (fun _ => rfl) (finiteOrbits_preimage _ hS (fun c _ => ho.sourceFinite c)) h

/-- A component of the transpose on geometric distributions in chosen Haar coordinates. -/
def transfer (ho : P.OrbitConditions) (e : Z.Ell) :
    stableGeom (Z.upper e) →ₗ[ℂ] sourceGeom Z.X :=
  ((LinearMap.proj e).comp L).dualMap.restrict (p := stableGeom (Z.upper e))
    (q := sourceGeom Z.X) (fun _ h => P.transfer_mem laws hL ho e h)

theorem transfer_apply (ho : P.OrbitConditions) (e : Z.Ell) (δ : stableGeom (Z.upper e))
    (x : Z.X.tests.Q) : (P.transfer laws hL ho e δ).val x = δ.val (L x e) := rfl

variable [Fintype Z.Ell]

def geometricSum (ho : P.OrbitConditions) :
    (∀ e, stableGeom (Z.upper e)) →ₗ[ℂ] sourceGeom Z.X :=
  ∑ e : Z.Ell, (P.transfer laws hL ho e).comp (LinearMap.proj e)

theorem geometricSum_apply (ho : P.OrbitConditions) (family : ∀ e, stableGeom (Z.upper e)) :
    (P.geometricSum laws hL ho family).val =
      ∑ e : Z.Ell, ((LinearMap.proj e).comp L).dualMap (family e).val := by
  rw [geometricSum, LinearMap.sum_apply, Submodule.coe_sum]
  rfl

theorem geometricSum_surjective (ho : P.OrbitConditions) (inj : Function.Injective L) :
    Function.Surjective (P.geometricSum laws hL ho) := by
  intro δ
  obtain ⟨_, _, _, family, _, he⟩ := P.sum_with_support laws hL inj ho.targetFinite δ
  exact ⟨family, Subtype.ext ((P.geometricSum_apply laws hL ho family).trans he.symm)⟩

theorem exists_geometricSum (ho : P.OrbitConditions)
    (h : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws)) :
    ∃ (L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic)
      (hL : (Z.diagram laws).Transfers (Z.rows laws) L),
      Function.Surjective (P.geometricSum laws hL ho) := by
  obtain ⟨L, hL, _, inj, _⟩ := h
  exact ⟨L, hL, P.geometricSum_surjective laws hL ho inj⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters
