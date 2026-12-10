import Langlands.Representation.RealReductive.DiscreteSeriesSliceReductionStatement
import Langlands.Representation.RealReductive.SplitComponentProductProof

/-! # Discrete-series existence and the norm-one group -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Every continuous real character of the norm-one group has square one, since
it extends to a continuous character of the ambient group by the split product. -/
theorem zeroReductive_zeroGroup_eq_top_of_split (hR : R.IsInnerType) :
    (R.zeroReductive hR).zeroGroup = ⊤ := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let project : G →* R.zeroGroup :=
    (MonoidHom.fst R.zeroGroup R.splitComponent).comp e.symm.toMulEquiv.toMonoidHom
  have hproject (m : R.zeroGroup) : project (m : G) = m := by
    change (e.symm (m : G)).1 = m
    have hm : e (m, 1) = (m : G) := by simpa using he (m, 1)
    rw [← hm, e.symm_apply_apply]
  rw [eq_top_iff]
  intro g _
  apply (R.zeroReductive hR).mem_zeroGroup.mpr
  intro χ hχ
  have h := R.mem_zeroGroup.mp g.property (χ.comp project) (hχ.comp e.symm.continuous.fst)
  change χ (project (g : G)) ^ 2 = 1 at h
  simpa only [hproject] using h

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The norm-one coefficient transfer implies the equivalence of the two existence
predicates. -/
theorem discreteSeriesSliceReduction : DiscreteSeriesSliceReductionStatement.{u, v, w} R := by
  intro hcentre hR _ _ μ hμ
  let S := R.zeroReductive hR
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let project : G →* R.zeroGroup :=
    (MonoidHom.fst R.zeroGroup R.splitComponent).comp e.symm.toMulEquiv.toMonoidHom
  have hproject (m : R.zeroGroup) : project (m : G) = m := by
    change (e.symm (m : G)).1 = m
    have hm : e (m, 1) = (m : G) := by simpa using he (m, 1)
    rw [← hm, e.symm_apply_apply]
  have hall (g : R.zeroGroup) : g ∈ S.zeroGroup := by
    change g ∈ (R.zeroReductive hR).zeroGroup
    rw [zeroReductive_zeroGroup_eq_top_of_split R hR]
    exact Subgroup.mem_top g
  let sliceEquiv : S.zeroGroup ≃ₜ* R.zeroGroup :=
    { toMulEquiv :=
        { toFun := Subtype.val
          invFun := fun g => ⟨g, hall g⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk hall }
  let μ₀ := μ.map sliceEquiv.symm
  have : μ.IsHaarMeasure := hμ
  have hμ₀ : μ₀.IsHaarMeasure := sliceEquiv.symm.isHaarMeasure_map μ
  have hmap : μ₀.map Subtype.val = μ := by
    change (μ.map sliceEquiv.symm).map sliceEquiv = μ
    have hf : Continuous (sliceEquiv : S.zeroGroup → R.zeroGroup) := sliceEquiv.continuous
    have hg : Continuous (sliceEquiv.symm : R.zeroGroup → S.zeroGroup) := sliceEquiv.symm.continuous
    rw [Measure.map_map hf.measurable hg.measurable,
      sliceEquiv.self_comp_symm, Measure.map_id]
  have hdisc (π : HilbertRepresentation.{v, w} G) :
      IsDiscreteSeries R π μ ↔ IsDiscreteSeries S (π.restrict R.zeroGroup) μ₀ :=
    ((hcentre 𝔸 G R hR π).2 μ μ₀ hmap).2
  refine ⟨μ₀, hμ₀, hmap, ?_⟩
  constructor
  · rintro ⟨π, hirr, hdiscrete, χ, _, hscalar⟩
    refine ⟨π.restrict R.zeroGroup, ⟨hirr.1, fun W hclosed hstable => hirr.2 W hclosed ?_⟩,
      (hdisc π).mp hdiscrete⟩
    intro g x hx
    obtain ⟨⟨m, a⟩, rfl⟩ := e.surjective g
    rw [he, map_mul, mul_apply_eq_comp, hscalar, map_smul]
    exact W.smul_mem (χ a : ℂ) (hstable m x hx)
  · rintro ⟨σ, hirr, hdiscrete⟩
    let π : HilbertRepresentation.{v, w} G :=
      { Space := σ.Space
        action := σ.action.comp project
        continuous_action := σ.continuous_action.comp
          (e.symm.continuous.fst.prodMap continuous_id) }
    have hrestrict : π.restrict R.zeroGroup = σ := by
      have ha : (σ.action.comp project).comp R.zeroGroup.subtype = σ.action := by
        ext m x
        change σ.action (project (m : G)) x = σ.action m x
        rw [hproject]
      cases σ
      simp only [π, HilbertRepresentation.restrict]
      congr
    refine ⟨π, ⟨hirr.1, ?_⟩, (hdisc π).mpr (hrestrict.symm ▸ hdiscrete), 1, continuous_const, ?_⟩
    · intro W hclosed hstable
      refine hirr.2 W hclosed fun m x hx => ?_
      have hm := hstable (m : G) x hx
      change σ.action (project (m : G)) x ∈ W at hm
      simpa only [hproject] using hm
    · intro a x
      have ha : e (1, a) = (a : G) := by simpa using he (1, a)
      have hp : project (a : G) = 1 := by
        change (e.symm (a : G)).1 = 1
        rw [← ha, e.symm_apply_apply]
      change σ.action (project (a : G)) x = ((1 : ℂˣ) : ℂ) • x
      simp [hp]

end Langlands.RealReductive
