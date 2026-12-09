import Langlands.Cohomology.ArtinComparison.ChartRowRelations
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicChartGerms
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Hironaka.AnalyticSpace.Oka.Main
import Hironaka.AnalyticSpace.Oka.Model
import Hironaka.AnalyticSpace.Coherent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Oka coherence on complex points of smooth schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Opposite Topology TopologicalSpace
open scoped ContDiff Manifold
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Cohomology.ArtinComparison

section ChartSections

variable {R : Over (Spec (.of ℂ))} {d : ℕ} (c : PointChart R d)

/-- The chart with values in the affine analytic model. -/
private def okaChart : OpenPartialHomeomorph (complexPoints R) (AnalyticSpace.Kn.{0} ℂ d) :=
  (complexPointChart c).transHomeomorph (AnalyticSpace.knCoord ℂ d).symm.toHomeomorph

private theorem okaChart_source : (okaChart c).source = (complexPointChart c).source := rfl

private theorem isComplexAnalyticAt_iff_of_okaChart {g : complexPoints R → ℂ}
    {y : complexPoints R} (hy : y ∈ (okaChart c).source) :
    IsComplexAnalyticAt g y ↔
      AnalyticAt ℂ (fun w => g ((okaChart c).symm w)) (okaChart c y) := by
  let F := fun w => g ((complexPointChart c).symm w)
  let k : AnalyticSpace.Kn.{0} ℂ d ≃L[ℂ] (Fin d → ℂ) := AnalyticSpace.knCoord ℂ d
  rw [isComplexAnalyticAt_iff_of_complexPointChart c (okaChart_source c ▸ hy)]
  change AnalyticAt ℂ F (complexPointChart c y) ↔
    AnalyticAt ℂ (F ∘ k) (k.symm (complexPointChart c y))
  constructor
  · intro h
    have h' : AnalyticAt ℂ F (k (k.symm (complexPointChart c y))) := by
      rwa [k.apply_symm_apply]
    exact h'.comp (k.toContinuousLinearMap.analyticAt _)
  · intro h
    have h' := h.comp (k.symm.toContinuousLinearMap.analyticAt (complexPointChart c y))
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h'

private abbrev Model := AnalyticSpace.Kn.{0} ℂ d
private abbrev modelSheaf := AnalyticSpace.sheafKn.{0} ℂ d

variable {U : Opens (complexPoints R)} {V : Opens (TopCat.of (Model (d := d)))}
variable (p : CorrespondingOpens (okaChart c) U V)

private def toModelSection (s : (complexHolomorphicSheaf R).presheaf.obj (op U)) :
    (modelSheaf (d := d)).presheaf.obj (op V) := by
  let e := okaChart c
  change complexHolomorphicSections R U at s
  change C^ω⟮𝓘(ℂ, Model (d := d)), V; 𝓘(ℂ), ℂ⟯
  refine ⟨fun z => s.1 ⟨e.symm z, p.symmMapsTo z.2⟩, ?_⟩
  intro z
  let y : U := ⟨e.symm z, p.symmMapsTo z.2⟩
  obtain ⟨g, hg, he⟩ := s.2 y
  have hz : e y.1 = z.1 := e.right_inv (p.target z.2)
  have ha : AnalyticAt ℂ (fun w => g (e.symm w)) z.1 := by
    rw [← hz]
    exact (isComplexAnalyticAt_iff_of_okaChart c (p.source y.2)).mp hg
  have hd :=
    (contMDiffAt_subtype_iff (n := ω) (U := V) (x := z)).mpr ha.contDiffAt.contMDiffAt
  refine hd.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun w : V => e.symm (w : Model (d := d))) z :=
    (e.symm.continuousAt (p.target z.2)).comp continuous_subtype_val.continuousAt
  filter_upwards [hc.tendsto.eventually he] with w hw
  exact hw (p.symmMapsTo w.2)

private def fromModelSection (s : (modelSheaf (d := d)).presheaf.obj (op V)) :
    (complexHolomorphicSheaf R).presheaf.obj (op U) := by
  let e := okaChart c
  let M := Model (d := d)
  let F : M → ℂ := Manifold.extendBy0 𝓘(ℂ, M) ω M s
  change complexHolomorphicSections R U
  refine ⟨fun y => s ⟨e y, p.mapsTo y.2⟩, ?_⟩
  intro y
  let z : V := ⟨e y, p.mapsTo y.2⟩
  have hF : AnalyticAt ℂ F z.1 := by
    apply ContDiffAt.analyticAt
    apply ContMDiffAt.contDiffAt
    apply (contMDiffAt_subtype_iff (U := V) (x := z)).mp
    change ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω (F ∘ Subtype.val) z
    rw [Manifold.extendBy0_comp_val]
    exact s.2 z
  refine ⟨F ∘ e, (isComplexAnalyticAt_iff_of_okaChart c (p.source y.2)).mpr ?_, ?_⟩
  · refine hF.congr ?_
    filter_upwards [e.open_target.mem_nhds (p.target z.2)] with w hw
    exact (congrArg F (e.right_inv hw)).symm
  · exact Eventually.of_forall fun w hw =>
      (Manifold.extendBy0_of_mem 𝓘(ℂ, M) ω M s (p.mapsTo hw)).symm

private def okaSectionEquiv :
    (complexHolomorphicSheaf R).presheaf.obj (op U) ≃+*
      (modelSheaf (d := d)).presheaf.obj (op V) where
  toFun := toModelSection c p
  invFun := fromModelSection c p
  left_inv s := by
    apply Subtype.ext
    funext y
    exact congrArg s.1 (Subtype.ext ((okaChart c).left_inv (p.source y.2)))
  right_inv s := by
    apply Subtype.ext
    funext z
    exact congrArg s.1 (Subtype.ext ((okaChart c).right_inv (p.target z.2)))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Identifies scalar holomorphic sections on the scheme with analytic sections in each chart. -/
private def okaChartSectionEquiv :
    ChartSectionEquiv (okaChart c) (complexHolomorphicSheaf R) (modelSheaf (d := d)) where
  equiv := okaSectionEquiv c
  map_res _ _ _ _ _ := rfl

end ChartSections

section KernelRelations

variable {X : TopCat.{u}} (O : X.Sheaf CommRingCat.{u})

private theorem liftGermFamily {V : Opens X} {x : X} (hx : x ∈ V)
    {I : Type*} [Finite I] (c : I → O.presheaf.stalk x) :
    ∃ (W : Opens X) (_ : W ≤ V) (hxW : x ∈ W) (s : I → O.presheaf.obj (op W)),
      ∀ i, O.presheaf.germ W x hxW (s i) = c i := by
  classical
  choose W hWV hxW s hs using fun i => O.presheaf.exists_le_germ_eq (c i) hx
  let T := V ⊓ ⨅ i, W i
  have hxT : x ∈ T := by
    change x ∈ (↑V : Set X) ∩ ↑(⨅ i, W i)
    simpa [Opens.coe_iInf] using And.intro hx (Set.mem_iInter.mpr hxW)
  have hTW (i : I) : T ≤ W i := inf_le_right.trans (iInf_le W i)
  refine ⟨T, inf_le_left, hxT, fun i => O.presheaf.map (homOfLE (hTW i)).op (s i), ?_⟩
  intro i
  rw [O.presheaf.germ_res_apply, hs i]

private theorem restrictFamilyEqOfGermEq {V : Opens X} {x : X} (hx : x ∈ V)
    {I : Type*} [Finite I] (s t : I → O.presheaf.obj (op V))
    (h : ∀ i, O.presheaf.germ V x hx (s i) = O.presheaf.germ V x hx (t i)) :
    ∃ (W : Opens X) (hWV : W ≤ V) (_ : x ∈ W), ∀ i,
      O.presheaf.map (homOfLE hWV).op (s i) = O.presheaf.map (homOfLE hWV).op (t i) := by
  classical
  choose W hxW f g heq using fun i => O.presheaf.germ_eq x hx hx (s i) (t i) (h i)
  let T := V ⊓ ⨅ i, W i
  have hxT : x ∈ T := by
    change x ∈ (↑V : Set X) ∩ ↑(⨅ i, W i)
    simpa [Opens.coe_iInf] using And.intro hx (Set.mem_iInter.mpr hxW)
  have hTW (i : I) : T ≤ W i := inf_le_right.trans (iInf_le W i)
  refine ⟨T, inf_le_left, hxT, fun i => ?_⟩
  have e : (homOfLE inf_le_left : T ⟶ V) = homOfLE (hTW i) ≫ f i :=
    Subsingleton.elim _ _
  rw [e, op_comp, Functor.map_comp]
  change O.presheaf.map (homOfLE (hTW i)).op (O.presheaf.map (f i).op (s i)) =
    O.presheaf.map (homOfLE (hTW i)).op (O.presheaf.map (f i).op (t i))
  rw [heq i, Subsingleton.elim (g i) (f i)]

variable {U V : Opens X} {p k : ℕ} (f : Fin p → O.presheaf.obj (op U)) (hVU : V ≤ U)
  (r : Fin k → Fin p → O.presheaf.obj (op V))
  (hspan : ∀ y (hy : y ∈ V),
    Manifold.relationSubmodule O (fun _ : Fin 1 => f) y (hVU hy) =
      Submodule.span (O.presheaf.stalk y) (Set.range fun l => fun j =>
        O.presheaf.germ V y hy (r l j)))

include hspan

private theorem stalkKernelGenerators_areRelations (l : Fin k) :
    ∑ j, O.presheaf.map (homOfLE hVU).op (f j) * r l j = 0 := by
  apply TopCat.Presheaf.section_ext O V
  intro y hy
  have hm : (fun j => O.presheaf.germ V y hy (r l j)) ∈
      Manifold.relationSubmodule O (fun _ : Fin 1 => f) y (hVU hy) := by
    rw [hspan y hy]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hr := (Manifold.mem_relKer_iff _ _).mp hm (0 : Fin 1)
  simpa only [map_sum, map_mul, map_zero, TopCat.Presheaf.germ_res_apply] using hr

private theorem stalkKernelGenerators_generateLocally {W : Opens X} (hWV : W ≤ V)
    (t : Fin p → O.presheaf.obj (op W))
    (ht : ∑ j, O.presheaf.map (homOfLE (hWV.trans hVU)).op (f j) * t j = 0)
    {y : X} (hy : y ∈ W) :
    ∃ (T : Opens X) (hTW : T ≤ W) (_ : y ∈ T) (c : Fin k → O.presheaf.obj (op T)),
      ∀ j, O.presheaf.map (homOfLE hTW).op (t j) =
        ∑ l, c l * O.presheaf.map (homOfLE (hTW.trans hWV)).op (r l j) := by
  have hm : (fun j => O.presheaf.germ W y hy (t j)) ∈
      Manifold.relationSubmodule O (fun _ : Fin 1 => f) y (hVU (hWV hy)) := by
    apply (Manifold.mem_relKer_iff _ _).mpr
    intro i
    have hg := congrArg (O.presheaf.germ W y hy) ht
    simpa only [map_sum, map_mul, map_zero, TopCat.Presheaf.germ_res_apply] using hg
  rw [hspan y (hWV hy)] at hm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  obtain ⟨A, hAW, hyA, b, hb⟩ := liftGermFamily O hy a
  let s (j : Fin p) := O.presheaf.map (homOfLE hAW).op (t j)
  let v (j : Fin p) := ∑ l, b l * O.presheaf.map (homOfLE (hAW.trans hWV)).op (r l j)
  have he (j : Fin p) : O.presheaf.germ A y hyA (s j) = O.presheaf.germ A y hyA (v j) := by
    have hj := congrFun ha j
    simpa only [s, v, map_sum, map_mul, hb, TopCat.Presheaf.germ_res_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj.symm
  obtain ⟨T, hTA, hyT, hT⟩ := restrictFamilyEqOfGermEq O hyA s v he
  refine ⟨T, hTA.trans hAW, hyT, fun l => O.presheaf.map (homOfLE hTA).op (b l), ?_⟩
  intro j
  simpa only [s, v, map_sum, map_mul, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, homOfLE_comp] using hT j

omit hspan

/-- Local stalkwise generation of the relation submodules implies local
generation of sectionwise relations. -/
private theorem hasLocallyGeneratedRowRelations_of_manifoldIsCoherent {S : TopCat.{0}}
    (A : S.Sheaf CommRingCat) (h : Manifold.IsCoherent A) :
    HasLocallyGeneratedRowRelations A := by
  intro U I _ f x
  let e := Fintype.equivFin I
  let f' (j : Fin (Fintype.card I)) := f (e.symm j)
  obtain ⟨V, hVU, hxV, k, r, hspan⟩ :=
    h U (Fintype.card I) 1 (fun _ => f') x x.property
  refine ⟨V, homOfLE hVU, hxV, k, fun l j => r l (e j), ?_, ?_⟩
  · intro l
    rw [← Equiv.sum_comp e.symm (fun j => A.presheaf.map (homOfLE hVU).op (f j) * r l (e j))]
    simpa only [Equiv.apply_symm_apply] using
      stalkKernelGenerators_areRelations A f' hVU r hspan l
  · intro W a t ht y
    have ha : homOfLE ((leOfHom a).trans hVU) = a ≫ homOfLE hVU := Subsingleton.elim _ _
    have ht' : ∑ j, A.presheaf.map (homOfLE ((leOfHom a).trans hVU)).op (f' j) *
        t (e.symm j) = 0 := by
      rw [ha]
      exact (Equiv.sum_comp e.symm (fun j =>
        A.presheaf.map (a ≫ homOfLE hVU).op (f j) * t j)).trans ht
    obtain ⟨T, hTW, hyT, c, hc⟩ :=
      stalkKernelGenerators_generateLocally A f' hVU r hspan (leOfHom a)
        (fun j => t (e.symm j)) ht' y.property
    have hb : homOfLE (hTW.trans (leOfHom a)) = homOfLE hTW ≫ a := Subsingleton.elim _ _
    exact ⟨T, homOfLE hTW, hyT, c, fun j => by
      simpa only [Equiv.symm_apply_apply, hb] using hc (e j)⟩

end KernelRelations

/-- On the complex points of a smooth complex scheme, scalar holomorphic functions form
a coherent sheaf of modules over themselves. -/
theorem isCoherent_complexHolomorphicStructure_of_smooth {R : Over (Spec (.of ℂ))}
    [Smooth R.hom] : (SheafOfModules.unit (complexHolomorphicRings R)).IsCoherent := by
  apply isCoherent_unit_of_hasLocallyGeneratedRowRelations (O := complexHolomorphicSheaf R)
  apply hasLocallyGeneratedRowRelations_of_charts (complexHolomorphicSheaf R)
  intro y
  obtain ⟨d, c, hy⟩ := exists_pointChart ((rationalPointEquiv ℂ R).symm y)
  refine ⟨TopCat.of (AnalyticSpace.Kn.{0} ℂ d), okaChart c, AnalyticSpace.sheafKn.{0} ℂ d,
    ?_, ?_, ⟨okaChartSectionEquiv c⟩⟩
  · rw [okaChart_source]
    exact (mem_complexPointChart_source c y).mpr hy
  · exact hasLocallyGeneratedRowRelations_of_manifoldIsCoherent _
      (AnalyticSpace.isCoherent_sheafKn (K := ℂ) d)

end Langlands.Cohomology.ArtinComparison
