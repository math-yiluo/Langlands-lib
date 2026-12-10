import Langlands.Analysis.SeveralComplex.HolomorphicCompactRestriction
import Langlands.Cohomology.ArtinComparison.ComplexChartHolomorphicExhaustion

/-! # The compact-open topology on scalar holomorphic sections -/

open CategoryTheory AlgebraicGeometry Filter Set Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.SeveralComplex

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))} {d : ℕ} {U V : Opens (complexPoints Y)}

/-- Scalar holomorphic sections realized in the compact-open continuous function space. -/
def complexHolomorphicContinuousSections (Y : Over (Spec (.of ℂ)))
    (U : Opens (complexPoints Y)) : Subalgebra ℂ C(U, ℂ) :=
  (complexHolomorphicSections Y U).comap (ContinuousMap.coeFnAlgHom ℂ)

instance (Y : Over (Spec (.of ℂ))) (U : Opens (complexPoints Y)) :
    IsTopologicalAddGroup (complexHolomorphicContinuousSections Y U) :=
  Submodule.isTopologicalAddGroup (complexHolomorphicContinuousSections Y U).toSubmodule

/-- Realizing scalar holomorphic sections as continuous functions preserves their algebra. -/
def complexHolomorphicContinuousSectionEquiv (Y : Over (Spec (.of ℂ)))
    (U : Opens (complexPoints Y)) :
    complexHolomorphicSections Y U ≃ₐ[ℂ] complexHolomorphicContinuousSections Y U where
  toFun f := ⟨⟨f.1, continuous_complexHolomorphicSection f⟩, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Restriction of scalar sections is continuous in the compact-open topologies. -/
def complexHolomorphicContinuousRestriction (h : V ≤ U) :
    complexHolomorphicContinuousSections Y U →L[ℂ] complexHolomorphicContinuousSections Y V :=
  ((continuousMapRestriction h).domRestrict (complexHolomorphicContinuousSections Y U).toSubmodule)
    |>.codRestrict (complexHolomorphicContinuousSections Y V).toSubmodule fun f =>
      (complexHolomorphicRestrict (homOfLE h) (Y := Y) ⟨f.1, f.2⟩).2

variable (c : PointChart Y d)

/-- The coordinate image of an open subset of a chart source is open. -/
theorem isOpen_complexPointChart_image (hU : (U : Set _) ⊆ (complexPointChart c).source) :
    IsOpen ((complexPointChart c) '' (U : Set _)) := by
  rw [(complexPointChart c).image_eq_target_inter_inv_preimage hU]
  exact (complexPointChart c).isOpen_inter_preimage_symm U.isOpen

/-- An open subset of a chart source is homeomorphic to its coordinate image. -/
def complexPointChartOn (hU : (U : Set _) ⊆ (complexPointChart c).source) :
    U ≃ₜ ((complexPointChart c) '' (U : Set _)) := by
  let e := complexPointChart c
  let r := e.restrOpen U U.isOpen
  have hr : r.source = (U : Set _) := inter_eq_right.mpr hU
  have htarget : e '' (U : Set _) = r.target := by
    rw [← hr]
    exact r.image_source_eq_target
  exact (Homeomorph.setCongr hr.symm).trans
    (r.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htarget.symm))

private theorem mem_holomorphicFunctions_chart_iff
    (hU : (U : Set _) ⊆ (complexPointChart c).source) (f : C(U, ℂ)) :
    f.comp ⟨(complexPointChartOn c hU).symm, (complexPointChartOn c hU).symm.continuous⟩ ∈
        holomorphicFunctions ((complexPointChart c) '' (U : Set _)) ↔
      f ∈ complexHolomorphicContinuousSections Y U := by
  let e := complexPointChart c
  rw [mem_holomorphicFunctions_iff (isOpen_complexPointChart_image c hU)]
  change (∀ w : e '' (U : Set _), ∃ G : (Fin d → ℂ) → ℂ, AnalyticAt ℂ G w.1 ∧
      ∀ᶠ z in 𝓝 w.1, ∀ hz : z ∈ e '' (U : Set _),
        f ((complexPointChartOn c hU).symm ⟨z, hz⟩) = G z) ↔
    ∀ y : U, ∃ g : complexPoints Y → ℂ, IsComplexAnalyticAt g y.1 ∧
      ∀ᶠ z in 𝓝 y.1, ∀ hz : z ∈ U, f ⟨z, hz⟩ = g z
  constructor
  · intro hf y
    obtain ⟨G, hG, he⟩ := hf (complexPointChartOn c hU y)
    refine ⟨G ∘ e, (isComplexAnalyticAt_iff_of_complexPointChart c (hU y.2)).mpr ?_, ?_⟩
    · exact hG.congr ((e.eventually_right_inverse' (hU y.2)).mono
        fun _ hz => congrArg G hz.symm)
    · have hcont := e.continuousAt (hU y.2)
      filter_upwards [hcont.preimage_mem_nhds he] with z hz h
      have h' := hz (mem_image_of_mem e h)
      rw [show (complexPointChartOn c hU).symm ⟨e z, mem_image_of_mem e h⟩ = ⟨z, h⟩
        from (complexPointChartOn c hU).symm_apply_apply ⟨z, h⟩] at h'
      exact h'
  · intro hf w
    let y := (complexPointChartOn c hU).symm w
    obtain ⟨g, hg, he⟩ := hf y
    have hw : w.1 ∈ e.target := by
      obtain ⟨z, hz, hez⟩ := w.2
      rw [← hez]
      exact e.map_source (hU hz)
    refine ⟨g ∘ e.symm, ?_, ?_⟩
    · have h := (isComplexAnalyticAt_iff_of_complexPointChart c (hU y.2)).mp hg
      change AnalyticAt ℂ (g ∘ e.symm) (e (e.symm w.1)) at h
      rwa [e.right_inv hw] at h
    · have hcont := e.symm.continuousAt hw
      filter_upwards [hcont.preimage_mem_nhds he] with z hz h
      exact hz ((complexPointChartOn c hU).symm ⟨z, h⟩).2

/-- In regular coordinates, scalar holomorphic sections with the compact-open topology
are continuously linearly equivalent to holomorphic functions on the coordinate open. -/
def complexHolomorphicSectionsChartEquiv
    (hU : (U : Set _) ⊆ (complexPointChart c).source) :
    complexHolomorphicContinuousSections Y U ≃L[ℂ]
      holomorphicFunctions ((complexPointChart c) '' (U : Set _)) := by
  let e := complexPointChartOn c hU
  let a : C(U, (complexPointChart c) '' (U : Set _)) := ⟨e, e.continuous⟩
  let b : C((complexPointChart c) '' (U : Set _), U) := ⟨e.symm, e.symm.continuous⟩
  have ha (g : holomorphicFunctions ((complexPointChart c) '' (U : Set _))) :
      g.1.comp a ∈ complexHolomorphicContinuousSections Y U := by
    apply (mem_holomorphicFunctions_chart_iff c hU (g.1.comp a)).mp
    have he : (g.1.comp a).comp b = g.1 := by
      ext w
      exact congrArg g.1 (e.apply_symm_apply w)
    rw [show (⟨e.symm, e.symm.continuous⟩ : C(_, U)) = b from rfl, he]
    exact g.2
  refine
    { toFun := fun f => ⟨f.1.comp b, (mem_holomorphicFunctions_chart_iff c hU f.1).mpr f.2⟩
      invFun := fun g => ⟨g.1.comp a, ha g⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := ((ContinuousMap.continuous_precomp b).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ContinuousMap.continuous_precomp a).comp
        continuous_subtype_val).subtype_mk _ }
  · intro f
    apply Subtype.ext
    ext y
    exact congrArg f.1 (e.symm_apply_apply y)
  · intro g
    apply Subtype.ext
    ext w
    exact congrArg g.1 (e.apply_symm_apply w)

/-- On a chart open, scalar holomorphic sections form a closed subalgebra of
the compact-open continuous function space. -/
theorem isClosed_complexHolomorphicContinuousSections
    (hU : (U : Set _) ⊆ (complexPointChart c).source) :
    IsClosed (complexHolomorphicContinuousSections Y U : Set C(U, ℂ)) := by
  let e := complexPointChartOn c hU
  let b : C((complexPointChart c) '' (U : Set _), U) := ⟨e.symm, e.symm.continuous⟩
  have ho := isOpen_complexPointChart_image c hU
  let : LocallyCompactSpace ((complexPointChart c) '' (U : Set _)) := ho.locallyCompactSpace
  have he : (fun f : C(U, ℂ) => f.comp b) ⁻¹'
      (holomorphicFunctions ((complexPointChart c) '' (U : Set _)) : Set C(_, ℂ)) =
      (complexHolomorphicContinuousSections Y U : Set C(U, ℂ)) :=
    Set.ext (mem_holomorphicFunctions_chart_iff c hU)
  rw [← he]
  exact (isClosed_holomorphicFunctions ho).preimage (ContinuousMap.continuous_precomp b)

/-- Scalar restriction between opens in a chart is compact when the closure of
the smaller open is compact and contained in the larger open. -/
theorem isCompactOperator_complexHolomorphicContinuousRestriction
    (hU : (U : Set _) ⊆ (complexPointChart c).source)
    (hK : IsCompact (closure (V : Set (complexPoints Y))))
    (hKU : closure (V : Set (complexPoints Y)) ⊆ (U : Set (complexPoints Y))) :
    IsCompactOperator (complexHolomorphicContinuousRestriction
      (subset_closure.trans hKU : V ≤ U)) := by
  let e := complexPointChart c
  have h : V ≤ U := subset_closure.trans hKU
  have hV : (V : Set _) ⊆ e.source := fun _ hx => hU (h hx)
  have hK' : IsCompact (e '' closure (V : Set _)) :=
    hK.image_of_continuousOn (e.continuousOn.mono (hKU.trans hU))
  have hsub : closure (e '' (V : Set _)) ⊆ e '' closure (V : Set _) :=
    closure_minimal (image_mono subset_closure) hK'.isClosed
  have hcompact := isCompactOperator_holomorphicRestriction (isOpen_complexPointChart_image c hU)
    (isOpen_complexPointChart_image c hV) (hK'.of_isClosed_subset isClosed_closure hsub)
    (hsub.trans (image_mono hKU))
  let eu := complexHolomorphicSectionsChartEquiv c hU
  let ev := complexHolomorphicSectionsChartEquiv c hV
  let r := holomorphicRestriction (subset_closure.trans (hsub.trans (image_mono hKU)))
  have heq : (fun f => ev.symm (r (eu f))) =
      ⇑(complexHolomorphicContinuousRestriction h) := by
    funext f
    apply Subtype.ext
    ext x
    change f.1 ⟨e.symm (e x), _⟩ = f.1 ⟨x, h x.2⟩
    exact congrArg f.1 (Subtype.ext (e.left_inv (hV x.2)))
  rw [← heq]
  exact (hcompact.comp_clm eu.toContinuousLinearMap).continuous_comp ev.symm.continuous

end Langlands.Cohomology.ArtinComparison
