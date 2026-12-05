import Langlands.Cohomology.ArtinComparison.AnalyticAlgebraFibres
import Langlands.Cohomology.ArtinComparison.BoundedCoveringLocalFreeness
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicOpenImmersion
import Mathlib.Topology.Covering.Basic

/-! # Fibres of the bounded holomorphic algebra on the covering locus -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Opposite
  TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X R : Over (Spec (.of ℂ))} {j : X ⟶ R} {T : TopCat} {π : T ⟶ complexPoints X}
variable {V : Opens (complexPoints R)}
local notation "ρ" => coveringAmbientMap j π
local notation "jℂ" => (CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ) j)

private def boundedCoveringEvaluateCocone (r : complexPoints R) :
    Cocone ((OpenNhds.inclusion r).op ⋙ boundedCoveringPresheaf j π) where
  pt := CommRingCat.of ({t : T // ρ t = r} → ℂ)
  ι :=
    { app V := CommRingCat.ofHom
        { toFun := fun f t => boundedCoveringEvaluate ⟨r, V.unop.2⟩ t f
          map_one' := rfl
          map_zero' := rfl
          map_add' _ _ := rfl
          map_mul' _ _ := rfl }
      naturality _ _ _ := rfl }

/-- Evaluation of a germ of bounded holomorphic functions at every point of the fibre. -/
def boundedCoveringStalkEvaluate (r : complexPoints R) :
    (boundedCoveringPresheaf j π).stalk r ⟶ CommRingCat.of ({t : T // ρ t = r} → ℂ) :=
  colimit.desc _ (boundedCoveringEvaluateCocone r)

theorem boundedCoveringStalkEvaluate_germ {r : complexPoints R} (hr : r ∈ V)
    (f : boundedCoveringSections j π V) (t : {t : T // ρ t = r}) :
    boundedCoveringStalkEvaluate r ((boundedCoveringPresheaf j π).germ V r hr f) t =
      boundedCoveringEvaluate ⟨r, hr⟩ t f := by
  erw [← ConcreteCategory.comp_apply]
  exact congrFun (ConcreteCategory.congr_hom
    (colimit.ι_desc (boundedCoveringEvaluateCocone r) (op (⟨V, hr⟩ : OpenNhds r))) f) t

theorem boundedCoveringStalkEvaluate_scalar {r : complexPoints R}
    (a : (complexHolomorphicPresheaf R).stalk r) (t : {t : T // ρ t = r}) :
    boundedCoveringStalkEvaluate r (analyticAlgebraStalkScalar (boundedCoveringSheafScalar j π) r a)
      t = complexHolomorphicStalkEvaluate r a := by
  obtain ⟨V, hr, b, rfl⟩ := (complexHolomorphicPresheaf R).exists_germ_eq a
  unfold analyticAlgebraStalkScalar
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact (boundedCoveringStalkEvaluate_germ hr (boundedCoveringScalar j π V b) t).trans
    (complexHolomorphicStalkEvaluate_germ hr b).symm

theorem analyticAlgebraFibreIdeal_boundedCovering_le (r : complexPoints R) :
    analyticAlgebraFibreIdeal (boundedCoveringSheafScalar j π) r ≤
      RingHom.ker (boundedCoveringStalkEvaluate (j := j) (π := π) r).hom := by
  unfold analyticAlgebraFibreIdeal
  erw [Ideal.map_le_iff_le_comap]
  intro a ha
  change complexHolomorphicStalkEvaluate r a = 0 at ha
  change boundedCoveringStalkEvaluate r
    (analyticAlgebraStalkScalar (boundedCoveringSheafScalar j π) r a) = 0
  funext t
  exact (boundedCoveringStalkEvaluate_scalar a t).trans ha

/-- Evaluation on the residue-field fibre of the bounded holomorphic algebra. -/
def boundedCoveringFibreEvaluate (r : complexPoints R) :
    analyticAlgebraFibre (boundedCoveringSheafScalar j π) r →ₐ[ℂ] ({t : T // ρ t = r} → ℂ) where
  __ := Ideal.Quotient.lift (analyticAlgebraFibreIdeal (boundedCoveringSheafScalar j π) r)
    (boundedCoveringStalkEvaluate (j := j) (π := π) r).hom
    (fun _ h => analyticAlgebraFibreIdeal_boundedCovering_le r h)
  commutes' c := by
    funext t
    change boundedCoveringStalkEvaluate r (analyticAlgebraStalkScalar
      (boundedCoveringSheafScalar j π) r (complexHolomorphicStalkConstants r c)) t = c
    rw [boundedCoveringStalkEvaluate_scalar, complexHolomorphicStalkEvaluate_constants]

variable [IsOpenImmersion j.left]

private theorem coveringAmbientMap_evenlyCovered (hπ : IsCoveringMap π) (x : complexPoints X) :
    IsEvenlyCovered ρ (jℂ x) {t : T // ρ t = jℂ x} := by
  have hj : IsOpenEmbedding jℂ := isOpenEmbedding_schemePointMap ℂ ℂ j
  have h := (hπ x).homeomorph_comp hj.isEmbedding.toHomeomorph
  exact (IsEvenlyCovered.subtypeVal_comp _ hj.isOpen_range h).to_isEvenlyCovered_preimage

variable {I : Type} [TopologicalSpace I]
  {chart : Bundle.Trivialization I (coveringAmbientMap j π : T → complexPoints R)}

private theorem isComplexAnalyticAt_coveringChartCoefficient
    (g : T → ℂ) (hg : IsBoundedCoveringFunctionOn j π V g)
    {r : complexPoints R} (hr : r ∈ V) (hc : r ∈ chart.baseSet) (k : I) :
    IsComplexAnalyticAt (Y := R) (fun q => g (chart.toOpenPartialHomeomorph.symm (q, k))) r := by
  let t := chart.toOpenPartialHomeomorph.symm (r, k)
  have ht : ρ t = r := chart.proj_symm_apply' hc
  obtain ⟨a, ha, he⟩ := hg.1 t (ht ▸ hr)
  rw [← ht]
  change IsComplexAnalyticAt (Y := R)
    (fun q => g (chart.toOpenPartialHomeomorph.symm (q, k))) (jℂ (π t))
  apply IsComplexAnalyticAt.of_openImmersion_pullback j
  apply IsComplexAnalyticAt.congr (Y := X) ha
  have hj : IsOpenEmbedding jℂ := isOpenEmbedding_schemePointMap ℂ ℂ j
  have hcont : ContinuousAt (fun q => chart.toOpenPartialHomeomorph.symm (q, k)) r :=
    chart.continuousAt_symm_prodMk_left hc
  have hcomp : ContinuousAt (fun x => chart.toOpenPartialHomeomorph.symm (jℂ x, k)) (π t) :=
    hcont.comp_of_eq (hj.continuous.continuousAt (x := π t)) ht
  have hself : chart.toOpenPartialHomeomorph.symm (jℂ (π t), k) = t := by
    change chart.toOpenPartialHomeomorph.symm (ρ t, k) = t
    rw [ht]
  have hnear : ∀ᶠ x in 𝓝 (π t),
      g (chart.toOpenPartialHomeomorph.symm (jℂ x, k)) =
        a (π (chart.toOpenPartialHomeomorph.symm (jℂ x, k))) :=
    hcomp (hself.symm ▸ he)
  have hc' : ∀ᶠ x in 𝓝 (π t), jℂ x ∈ chart.baseSet :=
    hj.continuous.continuousAt (chart.open_baseSet.mem_nhds (ht ▸ hc))
  filter_upwards [hnear, hc'] with x hx hx'
  have hπx : π (chart.toOpenPartialHomeomorph.symm (jℂ x, k)) = x :=
    hj.injective (chart.proj_symm_apply' hx')
  exact (hx.trans (congrArg a hπx)).symm

variable [DiscreteTopology I]

omit [IsOpenImmersion j.left] in
private theorem isBoundedCoveringFunctionOn_coveringChartLabels
    (hV : (V : Set (complexPoints R)) ⊆ chart.baseSet) (a : I → ℂ) {C : ℝ}
    (hC : ∀ k, ‖a k‖ ≤ C) :
    IsBoundedCoveringFunctionOn j π V (fun t => a (chart t).2) := by
  refine ⟨?_, fun _ _ => ⟨Set.univ, univ_mem, C, fun t _ => hC (chart t).2⟩⟩
  intro t ht
  refine ⟨fun _ => a (chart t).2, isComplexAnalyticAt_const (Y := X) _, ?_⟩
  have hcont : ContinuousAt (fun s => (chart s).2) t :=
    (chart.toOpenPartialHomeomorph.continuousAt (chart.mem_source.mpr (hV ht))).snd
  have he : ∀ᶠ s in 𝓝 t, (chart s).2 = (chart t).2 :=
    hcont ((isOpen_discrete {(chart t).2}).mem_nhds rfl)
  exact he.mono fun _ hs => congrArg a hs

omit [IsOpenImmersion j.left] in
private theorem boundedCoveringFibreEvaluate_surjective_of_chart [Fintype I] {r : complexPoints R}
    (hc : r ∈ chart.baseSet) :
    Function.Surjective (boundedCoveringFibreEvaluate (j := j) (π := π) r) := by
  classical
  let W : Opens (complexPoints R) := ⟨chart.baseSet, chart.open_baseSet⟩
  intro a
  let b (k : I) := a ⟨chart.toOpenPartialHomeomorph.symm (r, k), chart.proj_symm_apply' hc⟩
  let g (t : T) := b (chart t).2
  have hg : IsBoundedCoveringFunctionOn j π W g :=
    isBoundedCoveringFunctionOn_coveringChartLabels (chart := chart) Set.Subset.rfl b
      (C := ∑ k, ‖b k‖) fun k =>
        Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (Finset.mem_univ k)
  let f : boundedCoveringSections j π W := ⟨coveringFibreFunctionsOf j π W g, ⟨g, hg, rfl⟩⟩
  refine ⟨Ideal.Quotient.mk _ ((boundedCoveringPresheaf j π).germ W r hc f), ?_⟩
  funext t
  change boundedCoveringStalkEvaluate r ((boundedCoveringPresheaf j π).germ W r hc f) t = a t
  rw [boundedCoveringStalkEvaluate_germ]
  change b (chart t.1).2 = a t
  unfold b
  apply congrArg a
  apply Subtype.ext
  change chart.toOpenPartialHomeomorph.symm (r, (chart t.1).2) = t.1
  have ht : ρ t.1 ∈ chart.baseSet := t.2.symm ▸ hc
  exact (congrArg (fun q : complexPoints R =>
    chart.toOpenPartialHomeomorph.symm (q, (chart t.1).2)) t.2.symm).trans
      (chart.symm_apply_mk_proj (chart.mem_source.mpr ht))

private theorem boundedCoveringStalkEvaluate_mem_ideal_of_chart [Fintype I]
    {r : complexPoints R} (hc : r ∈ chart.baseSet)
    {z : (boundedCoveringPresheaf j π).stalk r} (hz : boundedCoveringStalkEvaluate r z = 0) :
    z ∈ analyticAlgebraFibreIdeal (boundedCoveringSheafScalar j π) r := by
  classical
  obtain ⟨V, hr, f, rfl⟩ := (boundedCoveringPresheaf j π).exists_germ_eq z
  obtain ⟨g, hg, he⟩ := f.2
  let W : Opens (complexPoints R) := V ⊓ ⟨chart.baseSet, chart.open_baseSet⟩
  let i : W ⟶ V := homOfLE inf_le_left
  have hrW : r ∈ W := ⟨hr, hc⟩
  let coeff (k : I) (q : complexPoints R) := g (chart.toOpenPartialHomeomorph.symm (q, k))
  let a (k : I) : complexHolomorphicSections R W :=
    ⟨fun q => coeff k q, fun q => ⟨coeff k,
      isComplexAnalyticAt_coveringChartCoefficient g hg q.2.1 q.2.2 k,
      Eventually.of_forall fun _ _ => rfl⟩⟩
  let label (k : I) (l : I) : ℂ := if l = k then 1 else 0
  let b (k : I) : boundedCoveringSections j π W :=
    ⟨coveringFibreFunctionsOf j π W (fun t => label k (chart t).2),
      ⟨_, isBoundedCoveringFunctionOn_coveringChartLabels (chart := chart) (V := W) (fun _ h => h.2)
        (label k) (C := 1) (fun l => by by_cases h : l = k <;> simp [label, h]), rfl⟩⟩
  have heq : boundedCoveringRestrict i f = ∑ k, boundedCoveringScalar j π W (a k) * b k := by
    apply boundedCoveringSections_ext
    intro q t
    have hq : (q : complexPoints R) ∈ chart.baseSet := q.2.2
    have ht : ρ t.1 ∈ chart.baseSet := t.2.symm ▸ hq
    have hsymm : chart.toOpenPartialHomeomorph.symm (q, (chart t.1).2) = t.1 := by
      exact (congrArg (fun p : complexPoints R =>
        chart.toOpenPartialHomeomorph.symm (p, (chart t.1).2)) t.2.symm).trans
          (chart.symm_apply_mk_proj (chart.mem_source.mpr ht))
    rw [map_sum]
    simp only [map_mul]
    change f.1 (i q) t = ∑ k, coeff k q * (if (chart t.1).2 = k then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change f.1 (i q) t = g (chart.toOpenPartialHomeomorph.symm (q, (chart t.1).2))
    rw [hsymm]
    exact (congrFun (congrFun he (i q)) t).symm
  have ha (k : I) : (complexHolomorphicPresheaf R).germ W r hrW (a k) ∈
      RingHom.ker (complexHolomorphicStalkEvaluate r).hom := by
    change complexHolomorphicStalkEvaluate r ((complexHolomorphicPresheaf R).germ W r hrW
      (a k)) = 0
    rw [complexHolomorphicStalkEvaluate_germ]
    let t : {t : T // ρ t = r} :=
      ⟨chart.toOpenPartialHomeomorph.symm (r, k), chart.proj_symm_apply' hc⟩
    have hzero := congrFun hz t
    rw [boundedCoveringStalkEvaluate_germ (j := j) (π := π) hr f t] at hzero
    change f.1 ⟨r, hr⟩ t = 0 at hzero
    change g t.1 = 0
    exact (congrFun (congrFun he ⟨r, hr⟩) t).trans hzero
  rw [← (boundedCoveringPresheaf j π).germ_res_apply i r hrW f]
  let germ : boundedCoveringSections j π W →+* (boundedCoveringSheaf j π).presheaf.stalk r :=
    ((boundedCoveringPresheaf j π).germ W r hrW).hom
  change germ (boundedCoveringRestrict i f) ∈ _
  rw [heq, map_sum]
  apply Ideal.sum_mem
  intro k _
  rw [map_mul]
  apply Ideal.mul_mem_right
  have hk := Ideal.mem_map_of_mem (analyticAlgebraStalkScalar (boundedCoveringSheafScalar j π)
    r).hom (ha k)
  unfold analyticAlgebraStalkScalar at hk
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hk
  exact hk

/-- On the covering locus, evaluation identifies the analytic fibre with functions on the
finite covering fibre. -/
def boundedCoveringFibreEquiv (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x}) (x : complexPoints X) :
    analyticAlgebraFibre (boundedCoveringSheafScalar j π) (jℂ x) ≃ₐ[ℂ]
      ({t : T // ρ t = jℂ x} → ℂ) := by
  classical
  let r := jℂ x
  let F := {t : T // ρ t = r}
  have hj : IsOpenEmbedding jℂ := isOpenEmbedding_schemePointMap ℂ ℂ j
  letI : Nonempty F := by
    obtain ⟨t, ht⟩ := hs x
    exact ⟨⟨t, congrArg (fun y : complexPoints X => jℂ y) ht⟩⟩
  letI : Finite F := by
    let := hf x
    exact Finite.of_injective
      (fun z : F => (⟨z.1, hj.injective z.2⟩ : {t : T // π t = x}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {t : T // π t = x} => z.1) h))
  letI := Fintype.ofFinite F
  have h := coveringAmbientMap_evenlyCovered (j := j) (π := π) hπ x
  haveI : DiscreteTopology F := h.1
  let chart : Bundle.Trivialization F (coveringAmbientMap j π : T → complexPoints R) :=
    h.toTrivialization
  have hc : r ∈ chart.baseSet := h.mem_toTrivialization_baseSet
  refine AlgEquiv.ofBijective (boundedCoveringFibreEvaluate (j := j) (π := π) r) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (boundedCoveringFibreEvaluate (j := j) (π := π) r)).mpr
    intro z hz
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact boundedCoveringStalkEvaluate_mem_ideal_of_chart (I := F) (chart := chart) hc hz
  · exact boundedCoveringFibreEvaluate_surjective_of_chart (I := F) (chart := chart) hc

theorem boundedCoveringFibreEquiv_apply_germ (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x}) (x : complexPoints X) (hr : jℂ x ∈ V)
    (f : boundedCoveringSections j π V) (t : {t : T // ρ t = jℂ x}) :
    boundedCoveringFibreEquiv hπ hs hf x
      (Ideal.Quotient.mk _ ((boundedCoveringPresheaf j π).germ V (jℂ x) hr f)) t =
      boundedCoveringEvaluate ⟨jℂ x, hr⟩ t f :=
  boundedCoveringStalkEvaluate_germ hr f t

end Langlands.Cohomology.ArtinComparison
