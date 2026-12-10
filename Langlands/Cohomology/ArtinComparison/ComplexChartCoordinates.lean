import Langlands.Cohomology.AnalyticSectionCoordinates
import Langlands.Cohomology.ComplexSectionLifting
import Langlands.Cohomology.ArtinComparison.ComplexChartHolomorphicExhaustion
import Langlands.Cohomology.ArtinComparison.HolomorphicStructureCoherence

/-! # Analytic section coordinates in regular complex charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite Set Topology TopologicalSpace
open scoped ContDiff Manifold
open Langlands.AlgebraicGeometry.PointManifold
open Stacks.SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

open private hasLocallyGeneratedRowRelations_of_manifoldIsCoherent from
  Langlands.Cohomology.ArtinComparison.HolomorphicStructureCoherence

/-- Evaluation in the affine analytic model. -/
def affineAnalyticSectionCoordinates (n : ℕ) :
    AnalyticSectionCoordinates (AnalyticSpace.sheafKn.{0} ℂ n)
      (AnalyticSpace.knCoord ℂ n) where
  isOpenEmbedding := (AnalyticSpace.knCoord ℂ n).toHomeomorph.isOpenEmbedding
  eval U :=
    { toFun := fun s x => (show (AnalyticSpace.sheafKn ℂ n).presheaf.obj (op U) from s) x
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  eval_injective _ _ _ h := by
    apply ContMDiffMap.ext
    exact congrFun h
  eval_res _ _ _ := rfl
  exists_analytic {U} s := by
    let M := AnalyticSpace.Kn.{0} ℂ n
    let k := AnalyticSpace.knCoord ℂ n
    let g : M → ℂ := Manifold.extendSection ℂ M s
    refine ⟨g ∘ k.symm, ?_, fun x => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hd : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω g x :=
        (Manifold.contMDiffOn_extendSection s).contMDiffAt (U.isOpen.mem_nhds hx)
      have hg := hd.contDiffAt.analyticAt
      have hk := k.symm.toContinuousLinearMap.analyticAt (k x)
      apply AnalyticAt.comp (f := k.symm) _ hk
      simpa only [k.symm_apply_apply] using hg
    · change g (k.symm (k x.val)) = s x
      rw [k.symm_apply_apply]
      exact Manifold.extendSection_of_mem ℂ M s x.property
  exists_section {U f} hf := by
    let k := AnalyticSpace.knCoord ℂ n
    refine ⟨⟨fun x => f (k x.val), fun x => ?_⟩, fun _ => rfl⟩
    exact (contMDiffAt_subtype_iff (U := U)).mpr
      (((hf _ ⟨x.val, x.property, rfl⟩).comp
        (k.toContinuousLinearMap.analyticAt x.val)).contDiffAt.contMDiffAt)

/-- Coherence of the analytic structure sheaf of the affine model. -/
theorem isCoherent_affineAnalyticStructure (n : ℕ) :
    IsCoherent (SheafOfModules.unit (LocallyFreeRank.toRingSheaf _
      (AnalyticSpace.sheafKn.{0} ℂ n))) := by
  unfold LocallyFreeRank.toRingSheaf
  apply AlgebraicGeometry.CoherentAbelian.stacksIsCoherent_of_isCoherent
  exact isCoherent_unit_of_hasLocallyGeneratedRowRelations
    (hasLocallyGeneratedRowRelations_of_manifoldIsCoherent _
      (AnalyticSpace.isCoherent_sheafKn (K := ℂ) n))

section Comparison

variable {X Y : TopCat.{0}} {n : ℕ} {e : X → Fin n → ℂ} {d : Y → Fin n → ℂ}
  {O : X.Sheaf CommRingCat} {A : Y.Sheaf CommRingCat}
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)
  {φ : OpenPartialHomeomorph X Y} (hφ : ∀ x ∈ φ.source, d (φ x) = e x)
  {U : Opens X} {V : Opens Y} (p : CorrespondingOpens φ U V)

include hφ in
private theorem exists_chartSectionImage (s : O.obj.obj (op U)) :
    ∃ t : A.obj.obj (op V), ∀ y : V,
      D.eval V t y = C.eval U s ⟨φ.symm y, p.symmMapsTo y.2⟩ := by
  obtain ⟨f, hf, he⟩ := C.exists_analytic s
  have h (y : V) : d y = e (φ.symm y) := by
    rw [← hφ (φ.symm y) (φ.map_target (p.target y.2)), φ.right_inv (p.target y.2)]
  have hf' : AnalyticOnNhd ℂ f (d '' (V : Set Y)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf _ ⟨φ.symm y, p.symmMapsTo hy, (h ⟨y, hy⟩).symm⟩
  obtain ⟨t, ht⟩ := D.exists_section hf'
  exact ⟨t, fun y => (ht y).trans ((congrArg f (h y)).trans (he ⟨_, p.symmMapsTo y.2⟩))⟩

private def chartSectionImage : O.obj.obj (op U) →+* A.obj.obj (op V) where
  toFun s := (exists_chartSectionImage C D hφ p s).choose
  map_one' := D.eval_injective _ (funext fun y => by
    rw [(exists_chartSectionImage C D hφ p 1).choose_spec y, map_one, map_one]
    rfl)
  map_mul' s t := D.eval_injective _ (funext fun y => by
    rw [(exists_chartSectionImage C D hφ p (s * t)).choose_spec y, map_mul, map_mul,
      Pi.mul_apply, Pi.mul_apply, (exists_chartSectionImage C D hφ p s).choose_spec y,
      (exists_chartSectionImage C D hφ p t).choose_spec y])
  map_zero' := D.eval_injective _ (funext fun y => by
    rw [(exists_chartSectionImage C D hφ p 0).choose_spec y, map_zero, map_zero]
    rfl)
  map_add' s t := D.eval_injective _ (funext fun y => by
    rw [(exists_chartSectionImage C D hφ p (s + t)).choose_spec y, map_add, map_add,
      Pi.add_apply, Pi.add_apply, (exists_chartSectionImage C D hφ p s).choose_spec y,
      (exists_chartSectionImage C D hφ p t).choose_spec y])

private theorem eval_chartSectionImage (s : O.obj.obj (op U)) (y : V) :
    D.eval V (chartSectionImage C D hφ p s) y = C.eval U s ⟨φ.symm y, p.symmMapsTo y.2⟩ :=
  (exists_chartSectionImage C D hφ p s).choose_spec y

include hφ in
private theorem coordinates_symm (y : Y) (hy : y ∈ φ.target) : e (φ.symm y) = d y := by
  rw [← hφ (φ.symm y) (φ.map_target hy), φ.right_inv hy]

set_option backward.isDefEq.respectTransparency false in
private def comparisonOfCoordinates : ChartSectionEquiv φ O A where
  equiv p :=
    { chartSectionImage C D hφ p with
      invFun := chartSectionImage D C (coordinates_symm hφ) p.symm
      left_inv s := C.eval_injective _ (funext fun x => by
        exact (eval_chartSectionImage D C (coordinates_symm hφ) p.symm _ x).trans
          ((eval_chartSectionImage C D hφ p s _).trans
            (congrArg (C.eval _ s) (Subtype.ext (φ.left_inv (p.source x.2))))))
      right_inv t := D.eval_injective _ (funext fun y => by
        exact (eval_chartSectionImage C D hφ p _ y).trans
          ((eval_chartSectionImage D C (coordinates_symm hφ) p.symm t _).trans
            (congrArg (D.eval _ t) (Subtype.ext (φ.right_inv (p.target y.2)))))) }
  map_res p p' i j s := D.eval_injective _ (funext fun y => by
    change D.eval _ (chartSectionImage C D hφ p' (O.obj.map i.op s)) y =
      D.eval _ (A.obj.map j.op (chartSectionImage C D hφ p s)) y
    exact (eval_chartSectionImage C D hφ p' (O.obj.map i.op s) y).trans
      ((C.eval_res i.le s _).trans
        (((D.eval_res j.le (chartSectionImage C D hφ p s) y).trans
          (eval_chartSectionImage C D hφ p s _)).symm)))

include C in
/-- A ring sheaf described by analytic functions in an open embedding
into finite-dimensional complex affine space is coherent. -/
theorem isCoherent_structure_of_analyticSectionCoordinates :
    IsCoherent (SheafOfModules.unit (LocallyFreeRank.toRingSheaf X O)) := by
  unfold LocallyFreeRank.toRingSheaf
  apply AlgebraicGeometry.CoherentAbelian.stacksIsCoherent_of_isCoherent
  apply isCoherent_unit_of_hasLocallyGeneratedRowRelations (O := O)
  apply hasLocallyGeneratedRowRelations_of_charts O
  intro x
  let k := AnalyticSpace.knCoord ℂ n
  let _ : Nonempty X := ⟨x⟩
  let H := k.symm ∘ e
  let hH : IsOpenEmbedding H := k.symm.toHomeomorph.isOpenEmbedding.comp C.isOpenEmbedding
  let φ := hH.toOpenPartialHomeomorph H
  have h : ∀ z ∈ φ.source, k (φ z) = e z := by
    intro z _
    rw [show φ z = H z from congrFun (hH.toOpenPartialHomeomorph_apply H) z]
    exact k.apply_symm_apply (e z)
  have hx : x ∈ φ.source := by
    change x ∈ (hH.toOpenPartialHomeomorph H).source
    rw [hH.toOpenPartialHomeomorph_source H]
    exact mem_univ x
  exact ⟨_, φ, AnalyticSpace.sheafKn.{0} ℂ n, hx,
    hasLocallyGeneratedRowRelations_of_manifoldIsCoherent _
      (AnalyticSpace.isCoherent_sheafKn (K := ℂ) n),
    ⟨comparisonOfCoordinates C (affineAnalyticSectionCoordinates n) h⟩⟩

end Comparison

section Schemes

variable {Y : Over (Spec (.of ℂ))} {n : ℕ} (c : PointChart Y n)
  {U : Opens (complexPoints Y)}
  (hU : (U : Set (complexPoints Y)) ⊆ (complexPointChart c).source)

private abbrev imageOpen (W : Opens U) : Opens (complexPoints Y) :=
  U.isOpenEmbedding.functor.obj W

private def chartEval (W : Opens U) :
    complexHolomorphicSections Y (imageOpen W) →+* (W → ℂ) where
  toFun s x := s.1 ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Scalar holomorphic sections on a regular chart are the analytic
functions in the coordinates of the chart. -/
def complexChartSectionCoordinates :
    AnalyticSectionCoordinates (X := TopCat.of U) (U.sheafRestrict.obj (complexHolomorphicSheaf Y))
      (fun x : U => complexPointChart c x.val) where
  isOpenEmbedding := by
    have h := (complexPointChart c).isOpen_image_of_subset_source U.isOpen hU
    exact h.isOpenEmbedding_subtypeVal.comp
      ((complexPointChart c).homeomorphOfImageSubsetSource hU rfl).isOpenEmbedding
  eval := chartEval
  eval_injective W s t h := by
    apply Subtype.ext
    funext x
    obtain ⟨y, hy, he⟩ := x.2
    have hxy : (⟨y.val, ⟨y, hy, rfl⟩⟩ : imageOpen W) = x := Subtype.ext he
    exact (congrArg s.val hxy).symm.trans ((congrFun h ⟨y, hy⟩).trans (congrArg t.val hxy))
  eval_res _ _ _ := rfl
  exists_analytic {W} s := by
    let B := imageOpen W
    have hB : (B : Set (complexPoints Y)) ⊆ (complexPointChart c).source := by
      rintro _ ⟨x, _, rfl⟩
      exact hU x.property
    refine ⟨chartSection c s, (analyticOnNhd_chartSection c hB s).mono ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    · intro x
      change chartSection c s (complexPointChart c x.1.1) = chartEval W s x
      let t : complexHolomorphicSections Y B := s
      change chartSection c t (complexPointChart c x.1.1) = chartEval W t x
      unfold chartSection
      rw [(complexPointChart c).left_inv (hU x.1.2)]
      simp only [show x.1.1 ∈ B from ⟨x.1, x.2, rfl⟩, dite_true]
      rfl
  exists_section {W f} hf := by
    let B := imageOpen W
    let φ := complexPointChart c
    refine ⟨(⟨fun x => f (φ x.val), ?_⟩ : complexHolomorphicSections Y B), fun _ => rfl⟩
    rintro ⟨x, ⟨y, hy, rfl⟩⟩
    have hx : y.val ∈ φ.source := hU y.2
    refine ⟨f ∘ φ, (isComplexAnalyticAt_iff_of_complexPointChart c hx).mpr ?_,
      Eventually.of_forall fun _ _ => rfl⟩
    apply (hf _ ⟨y, hy, rfl⟩).congr
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
    exact (congrArg f (φ.right_inv hz)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Both complex coefficient functors use the same constant sections. -/
theorem analyticModuleToComplexSheaf_complexChart :
    analyticModuleToComplexSheaf (complexChartSectionCoordinates c hU) =
      complexAnalyticModuleOnToComplexSheaf Y U := by
  unfold analyticModuleToComplexSheaf complexAnalyticModuleOnToComplexSheaf
  congr 1
  congr 1
  ext z
  apply (complexChartSectionCoordinates c hU).eval_injective _
  funext x
  rw [AnalyticSectionCoordinates.eval_ofComplex]
  rfl

end Schemes

end Langlands.Cohomology.ArtinComparison
