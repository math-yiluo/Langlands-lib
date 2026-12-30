import Langlands.Endoscopy.Archimedean.DiscreteTypesProof
import Langlands.Endoscopy.Archimedean.FiniteExtensionsProof
import Langlands.Endoscopy.Archimedean.FullDiscreteTypes
import Langlands.Representation.RealReductive.ConnectedDiscreteSeriesParameter
import Langlands.Representation.RealReductive.FiniteIndexScalarRecognition
import Langlands.Representation.RealReductive.IdentityComponentLevi

noncomputable section

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open scoped Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace FullDiscreteTypes

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {d : ℕ}
  (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)

private theorem unitary {π : HilbertRepresentation.{v,w} G} (h : R.zeroGroup = ⊤)
    (hu : IsUnitaryOnZeroGroup R π) : π.IsUnitary :=
  fun g => hu ⟨g, h.symm ▸ Subgroup.mem_top g⟩

set_option maxHeartbeats 1400000 in
private theorem connected [ConnectedSpace G] (hc : R.HasCompactCartan)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ F : Set (HilbertRepresentation.{v,w} G), F.Finite ∧
      (∀ π ∈ F, π.IsIrreducible ∧ π.IsUnitary) ∧
      ∀ π : HilbertRepresentation.{v,w} G, π.IsIrreducible → IsDiscreteSeries R π μ →
        intertwiners π.action R.maximalCompact d τ ≠ ⊥ → ∃ π' ∈ F, π.IsEquivalent π' := by
  obtain ⟨t,ht⟩ := hc
  let hI := R.isInnerType_of_connectedSpace
  let S := R.zeroReductive hI
  let e := (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm
  let : ConnectedSpace R.zeroGroup := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  have he (g : G) : S.toUnits (e g) = R.toUnits g := rfl
  have hD : R.dagger = S.dagger := rfl
  let t' := R.subalgebraOfToUnitsEquiv S e he t
  have ht' := R.isCompactCartan_subalgebraOfToUnitsEquiv S e he t hD ht
  let E := R.zeroGroupEquivOfToUnitsEquiv S e
  let f : S.maximalCompact →* R.maximalCompact := {
    toFun k := ⟨(k : R.zeroGroup), (R.mem_maximalCompact_zeroReductive_iff hI k).mp k.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  obtain ⟨D,hDfin,hDrep,hcover⟩ := (discreteTypes.{u,v,w} R hI inferInstance
    (μ.map E) (E.isHaarMeasure_map μ) t' ht' d (τ.comp f)).2
  let pull (σ : HilbertRepresentation.{v,w} R.zeroGroup) := σ.comapEquiv e
  refine ⟨pull '' D, hDfin.image pull, ?_, ?_⟩
  · rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨hi,hd,_⟩ := hDrep σ hσ
    exact ⟨(σ.isIrreducible_comap_iff e.toMonoidHom e.continuous e.surjective).mpr hi,
      fun g => unitary S (R.zeroGroup_zeroReductive hI) hd.1 (e g)⟩
  intro π hi hd hτ
  let π' := π.comapEquiv e.symm
  have hi' : π'.IsIrreducible :=
    (π.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr hi
  have hd' : IsDiscreteSeries S π' (μ.map E) :=
    ⟨R.isUnitaryOnZeroGroup_comapEquiv_symm S e π hd.1,
      R.hasLpCoefficients_comapEquiv_symm S e he π hD hd.2⟩
  obtain ⟨T,hT,hT0⟩ := (Submodule.ne_bot_iff _).mp hτ
  have hτ' : intertwiners π'.action S.maximalCompact d (τ.comp f) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨T,fun k x => hT (f k) x,hT0⟩
  obtain ⟨σ,hσ,a,ha⟩ := hcover π' hi' hd' hτ'
  exact ⟨pull σ, Set.mem_image_of_mem pull hσ, a, fun g x => ha (e g) x⟩

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

private theorem projects {π : HilbertRepresentation.{v,w} G} (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (hτ : intertwiners π.action R.maximalCompact d τ ≠ ⊥)
    (σ : HilbertRepresentation.{v,w} H) (hsi : σ.IsIrreducible) (hsu : σ.IsUnitary)
    (j : σ.Space →ₗᵢ[ℂ] π.Space) (hj : ∀ (h : H) x, j (σ.action h x) = π.action h (j x)) :
    intertwiners σ.action (S).maximalCompact d (τ.comp R.identityCompactInclusion) ≠ ⊥ := by
  let _ : (H).Normal := (compactCartanIdentityComponent R).1
  let B := j.toContinuousLinearMap.adjoint
  have hB : ∀ (h : H) y, B (π.action h y) = σ.action h (B y) :=
    adjoint_mem_boundedIntertwiners σ.action (π.action.comp (H).subtype) hsu
      (fun h => hu h) ⟨j.toContinuousLinearMap,hj⟩
  have hB0 : B ≠ 0 := by
    let _ : Nontrivial σ.Space := hsi.1
    obtain ⟨z,hz⟩ := exists_ne (0 : σ.Space)
    intro h
    have he : B (j z) = z := DFunLike.congr_fun j.adjoint_comp_self z
    rw [h] at he
    exact hz he.symm
  obtain ⟨T,hT,hT0⟩ := (Submodule.ne_bot_iff _).mp hτ
  refine (Submodule.ne_bot_iff _).mpr ⟨B.toLinearMap.comp T, ?_, ?_⟩
  · intro k x
    change B (T (τ (R.identityCompactInclusion k) *ᵥ x)) = _
    rw [hT]
    exact hB (k : H) (T x)
  intro h
  have hz (x) : B (T x) = 0 := DFunLike.congr_fun h x
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hT0
  let L := ContinuousLinearMap.toSpanSingleton ℂ (T x)
  have hL : L ≠ 0 := by
    intro he
    apply hx
    simpa [L] using DFunLike.congr_fun he (1 : ℂ)
  obtain ⟨g,hg⟩ := exists_nonzero_translated_composite hi L B hL hB0
  obtain ⟨k,hk⟩ := (compactCartanIdentityComponent R).2.1 (g : G ⧸ H)
  let b : H := ⟨g * (k : G)⁻¹, by
    simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp hk.symm)⟩
  have he : (b : G) * k = g := inv_mul_cancel_right _ _
  apply hg
  refine ContinuousLinearMap.ext fun c => ?_
  change B (π.action g (c • T x)) = 0
  rw [← he, map_mul, mul_apply_eq_comp, hB, map_smul (π.action _), ← hT k x,
    map_smul B, hz, smul_zero, map_zero]

private theorem through_model (π : HilbertRepresentation.{v,w} G)
    (σ ρ : HilbertRepresentation.{v,w} H) (hi : ρ.IsIrreducible)
    (j : σ.Space →ₗᵢ[ℂ] π.Space) (hj : ∀ (h : H) x, j (σ.action h x) = π.action h (j x))
    (he : σ.IsEquivalent ρ) : ∃ T : ρ.Space →L[ℂ] π.Space, T ≠ 0 ∧
      ∀ (h : H) x, T (ρ.action h x) = π.action (h : G) (T x) := by
  obtain ⟨e,he⟩ := he
  refine ⟨j.toContinuousLinearMap.comp e.symm.toContinuousLinearMap, ?_, ?_⟩
  · let _ : Nontrivial ρ.Space := hi.1
    obtain ⟨x,hx⟩ := exists_ne (0 : ρ.Space)
    intro h
    apply hx
    apply e.symm.injective
    apply j.injective
    rw [map_zero, map_zero]
    exact DFunLike.congr_fun h x
  intro h x
  have h' : e.symm (ρ.action h x) = σ.action h (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  change j (e.symm (ρ.action h x)) = _
  rw [h', hj]
  rfl

end FullDiscreteTypes

open FullDiscreteTypes

set_option maxHeartbeats 2000000 in
/-- Finiteness for the full group by detection on an identity component
constituent followed by finite-index induction. -/
theorem fullDiscreteTypes : FullDiscreteTypesStatement.{u,v,w} := by
  classical
  intro A _ _ _ _ _ G _ _ _ R hc d τ Q
  let H := Subgroup.connectedComponentOfOne G
  let S := R.identityComponent
  let _ : H.Normal := (compactCartanIdentityComponent R).1
  let _ : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let _ : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hcS : S.HasCompactCartan := (compactCartanIdentityComponent R).2.2.2.1.mpr hc
  obtain ⟨t,ht⟩ := hc
  have h₀ : R.zeroGroup = ⊤ := by
    refine top_unique fun g _ => ?_
    obtain ⟨k,hk⟩ := (compactCartanIdentityComponent R).2.1 (g : G ⧸ H)
    have hb : g / (k : G) ∈ H := QuotientGroup.eq_iff_div_mem.mp hk.symm
    have hle := R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
      (R.lieSplitComponent_eq_bot_of_isCompactCartan ht)
    simpa only [div_mul_cancel] using R.zeroGroup.mul_mem (hle hb)
      (R.maximalCompact_le_zeroGroup k.property)
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ := R.t2Space
  let _ := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := Measure.haar
  let _ : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure R.zeroGroup).IsHaarMeasure
  let ν := R.componentSliceMeasure h₀ μ
  let _ : ν.IsHaarMeasure := R.isHaarMeasure_componentSliceMeasure h₀
    (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) μ
  obtain ⟨D,hD,hd,cover⟩ := connected.{u,v,w} S (τ.comp R.identityCompactInclusion) hcS ν
  let _ := hD.fintype
  have hu (π) (hπ : π ∈ Q) : π.IsUnitary :=
    unitary R h₀ (R.isDiscreteSeries_of_irreducibleDiscreteSeries μ hπ.1).1
  let fibre (ρ : D) := {π ∈ Q | ∃ T : ρ.val.Space →L[ℂ] π.Space, T ≠ 0 ∧
    ∀ (h : H) x, T (ρ.val.action h x) = π.action (h : G) (T x)}
  have hf (ρ : D) := finiteExtensions H ρ.val (hd ρ ρ.property).1 (hd ρ ρ.property).2
    (fibre ρ) (fun π hπ => ⟨hπ.1.1.1,hu π hπ.1,hπ.2⟩)
  choose F hsub hfin hrep using hf
  refine ⟨⋃ ρ, F ρ, ?_, Set.finite_iUnion hfin, ?_⟩
  · intro π hπ
    obtain ⟨ρ,hρ⟩ := Set.mem_iUnion.mp hπ
    exact (hsub ρ hρ).1
  intro π hπ
  obtain ⟨_,σ,hσ,j,hj⟩ := R.exists_connectedDiscreteSeriesParameter h₀ μ ht hπ.1
  have hi := hσ.2.2.2.2.1
  have hds := hσ.2.2.2.2.2.1
  have hsu := unitary S (S.zeroGroup_eq_top_of_isCompactCartan hσ.1) hds.1
  have hτ := projects R τ hπ.1.1 (hu π hπ) hπ.2 σ hi hsu j hj
  obtain ⟨ρ,hρ,he⟩ := cover σ hi hds hτ
  let a : D := ⟨ρ,hρ⟩
  have hmem : π ∈ fibre a := ⟨hπ, through_model π σ ρ (hd ρ hρ).1 j hj he⟩
  obtain ⟨π',hπ',he'⟩ := hrep a π hmem
  exact ⟨π', Set.mem_iUnion.mpr ⟨a,hπ'⟩, he'⟩

end Langlands.Endoscopy.Archimedean
