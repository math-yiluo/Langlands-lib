import Langlands.Geometry.Analytic.LocalizedChartSections
import Langlands.Geometry.Analytic.CompatibleStrongOriginalRestriction
import Langlands.Geometry.Analytic.CompatibleStrongLocalization
import Langlands.Geometry.Analytic.AtlasDomainMapChartChange

/-! # The original section algebra under saturation of an affinoid atlas -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic

open PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace IndexedAffinoidAtlas.ChartSections

variable {X : Type v} [TopologicalSpace X] (a : IndexedAffinoidAtlas.{u, v, w} K X)

private def algebraOfEq {R S : PresentedAffinoidAlgebra K} (h : R = S) : R ≃ₐ[K] S := by
  cases h
  exact AlgEquiv.refl

omit [CompleteSpace K] in
private theorem algebraOfEq_apply_heq {R S : PresentedAffinoidAlgebra K} (h : R = S) (x : R) :
    HEq (algebraOfEq h x) x := by
  cases h
  rfl

omit [CompleteSpace K] in
private theorem bounded_apply_heq {R R' S S' : PresentedAffinoidAlgebra K}
    (hR : R = R') (hS : S = S') {f : BoundedAlgHom K R S} {f' : BoundedAlgHom K R' S'}
    (hf : HEq f f') {x : R} {x' : R'} (hx : HEq x x') :
    HEq (f x) (f' x') := by
  cases hR
  cases hS
  cases eq_of_heq hf
  cases eq_of_heq hx
  rfl

private def originalValue (s : a.saturatedAtlas.ChartSections) (i : a.Index) : a.algebra i :=
  algebraOfEq (a.saturatedAtlas_original_algebra i) (eval (a.originalSaturatedIndex i) s)

private theorem originalValue_heq (s : a.saturatedAtlas.ChartSections) (i : a.Index) :
    HEq (originalValue a s i) (eval (a.originalSaturatedIndex i) s) :=
  algebraOfEq_apply_heq _ _

/-- Read the original chart components of a section on the saturated atlas,
with the chosen original algebras identified by their canonical equalities. -/
def restrictSaturation : a.saturatedAtlas.ChartSections →ₐ[K] a.ChartSections where
  toFun s := ⟨originalValue a s, fun i j h => by
    have h' : range (a.saturatedAtlas.chart (a.originalSaturatedIndex i)) ⊆
        range (a.saturatedAtlas.chart (a.originalSaturatedIndex j)) := by
      rw [a.saturatedAtlas_original_range, a.saturatedAtlas_original_range]
      exact h
    have hc := bounded_apply_heq (a.saturatedAtlas_original_algebra j)
      (a.saturatedAtlas_original_algebra i) (a.saturatedAtlas_original_restriction_heq i j h h')
      (originalValue_heq a s j).symm
    exact eq_of_heq (hc.symm.trans
      ((heq_of_eq (s.restriction_eval _ _ h')).trans (originalValue_heq a s i).symm))⟩
  map_zero' := ext fun i => map_zero (algebraOfEq (a.saturatedAtlas_original_algebra i))
  map_one' := ext fun i => map_one (algebraOfEq (a.saturatedAtlas_original_algebra i))
  map_add' _ _ := ext fun i => map_add (algebraOfEq (a.saturatedAtlas_original_algebra i)) _ _
  map_mul' _ _ := ext fun i => map_mul (algebraOfEq (a.saturatedAtlas_original_algebra i)) _ _
  commutes' c := ext fun i => (algebraOfEq (a.saturatedAtlas_original_algebra i)).commutes c

private def extendedValue (s : a.ChartSections) (S : a.saturatedAtlas.Index) :
    a.saturatedAtlas.algebra S :=
  let U := a.saturatedRepresentative S
  U.domain.baseMap (eval U.index s)

private def extendSaturation (s : a.ChartSections) : a.saturatedAtlas.ChartSections :=
  ⟨extendedValue a s, fun S T h => by
    let U := a.saturatedRepresentative S
    let V := a.saturatedRepresentative T
    let p := a.saturatedInclusion S T h
    have hc : a.IsMapChartChange U.index V.index U.algebra U.domain.baseMap
        (p.restriction.comp V.domain.baseMap) := by
      rw [p.restriction_eq]
      exact a.domainRestriction_isMapChartChange U.index V.index U.domain V.domain p.subset
    exact (eval_eq_of_mapChartChange s U.index V.index U.algebra U.domain.baseMap
      (p.restriction.comp V.domain.baseMap)
      (a.domainBaseMap_image_chart U.index V.index U.domain
        (a.domainSubset_chart U.index V.index U.domain V.domain p.subset)) hc).symm⟩

private theorem extendedValue_original_heq (s : a.ChartSections) (i : a.Index) :
    HEq (extendedValue a s (a.originalSaturatedIndex i)) (eval i s) := by
  have h (U : LocalDomain a) (hU : U = a.originalLocalDomain i) :
      HEq (U.domain.baseMap (eval U.index s)) (eval i s) := by
    subst U
    rfl
  exact h _ (a.saturatedRepresentative_original i)

private theorem restrictSaturation_extend (s : a.ChartSections) :
    restrictSaturation a (extendSaturation a s) = s := by
  apply ext
  intro i
  exact eq_of_heq ((originalValue_heq a (extendSaturation a s) i).trans
    (extendedValue_original_heq a s i))

private theorem injective_restrictSaturation : Function.Injective (restrictSaturation a) := by
  intro s t he
  apply ext
  intro S
  let U := a.saturatedRepresentative S
  let i := U.index
  let I := a.originalSaturatedIndex i
  have hSI : range (a.saturatedAtlas.chart S) ⊆ range (a.saturatedAtlas.chart I) := by
    rw [a.saturatedAtlas_original_range]
    rintro _ ⟨x, rfl⟩
    exact ⟨U.domain.spectrumMap x, rfl⟩
  have hi : eval I s = eval I t :=
    (algebraOfEq (a.saturatedAtlas_original_algebra i)).injective
      (congrArg (eval i) he)
  exact (s.restriction_eval S I hSI).symm.trans
    ((congrArg (a.saturatedAtlas.restriction S I hSI) hi).trans (t.restriction_eval S I hSI))

/-- Saturation preserves the actual section algebra. The inverse extends
each original element to its full local-domain algebras. -/
def saturationEquiv : a.saturatedAtlas.ChartSections ≃ₐ[K] a.ChartSections :=
  AlgEquiv.ofBijective (restrictSaturation a) ⟨injective_restrictSaturation a, fun s =>
    ⟨extendSaturation a s, restrictSaturation_extend a s⟩⟩

/-- The inverse equivalence uses the full structural map from the original
parent of each chosen local domain. -/
theorem eval_saturationEquiv_symm (s : a.ChartSections) (S : a.saturatedAtlas.Index) :
    eval S ((saturationEquiv a).symm s) =
      let U := a.saturatedRepresentative S
      U.domain.baseMap (eval U.index s) := by
  have h : (saturationEquiv a).symm s = extendSaturation a s :=
    (saturationEquiv a).injective (((saturationEquiv a).apply_symm_apply s).trans
      (restrictSaturation_extend a s).symm)
  exact congrArg (eval S) h

end IndexedAffinoidAtlas.ChartSections

namespace CompatibleAtlasPresentation

open IndexedAffinoidAtlas.ChartSections

private abbrev saturatedObject (A : CompatibleAtlasPresentation.{u, v, w} K) :
    CompatibleAtlasPresentation.{u, v, v} K :=
  SaturatedAtlasPresentation.compatibleFunctor.obj (saturationFunctor.obj A)

private abbrev saturatedMap {A B : CompatibleAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) : saturatedObject A ⟶ saturatedObject B :=
  SaturatedAtlasPresentation.compatibleFunctor.map (saturationFunctor.map f)

/-- Original chart evaluation commutes with the full pullback along
the saturated extension of a compatible strong map. -/
theorem restrictSaturation_comp_pullback {A B : CompatibleAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) :
    (restrictSaturation A.presentation.atlas).comp (chartSectionPullback (saturatedMap f)) =
      (chartSectionPullback f).comp (restrictSaturation B.presentation.atlas) := by
  let a := A.presentation.atlas
  let b := B.presentation.atlas
  apply AlgHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  obtain ⟨j, hj⟩ := f.target_exists i
  let I := a.originalSaturatedIndex i
  let J := b.originalSaturatedIndex j
  let F := saturatedMap f
  have hF := f.toStrongHom.saturationExtension_original_admissible i j hj
  change originalValue a (chartSectionPullback F s) i =
    eval i (chartSectionPullback f (restrictSaturation b s))
  rw [eval_chartSectionPullback f (restrictSaturation b s) i j hj]
  have hp := f.toStrongHom.saturationExtension_pullback_original f.coherent i j hj
  change HEq (F.pullback I J hF) (f.pullback i j hj) at hp
  have hvalue : HEq (F.pullback I J hF (eval (a := b.saturatedAtlas) J s))
      (f.pullback i j hj (originalValue b s j)) :=
    bounded_apply_heq (b.saturatedAtlas_original_algebra j) (a.saturatedAtlas_original_algebra i)
      hp (originalValue_heq b s j).symm
  have hcast := originalValue_heq a (chartSectionPullback F s) i
  have hsat := eval_chartSectionPullback F s I J hF
  exact eq_of_heq (hcast.trans ((heq_of_eq hsat).trans hvalue))

private theorem chartSectionPullback_bijective {A B : CompatibleAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) (hf : f.toStrongHom.IsQuasiIso) :
    Function.Bijective (chartSectionPullback f) := by
  let eA := saturationEquiv A.presentation.atlas
  let eB := saturationEquiv B.presentation.atlas
  have hb : Function.Bijective (chartSectionPullback (saturatedMap f)) :=
    chartSectionPullback_bijective_of_quasiIso (saturatedMap f)
      ((f.isQuasiIso_saturationExtension_iff).mpr hf)
      (saturationFunctor.obj A).hasAllLocalDomains (saturationFunctor.obj B).hasAllLocalDomains
  have he : (eA : _ → _) ∘ chartSectionPullback (saturatedMap f) = chartSectionPullback f ∘ eB :=
    congrArg (fun p : _ →ₐ[K] _ => (p : _ → _)) (restrictSaturation_comp_pullback f)
  apply (Function.Bijective.of_comp_iff (chartSectionPullback f) eB.bijective).mp
  rw [← he]
  exact eA.bijective.comp hb

private theorem chartSectionFunctor_inverts_quasiIsomorphisms :
    (quasiIsomorphisms (K := K) :
      MorphismProperty (CompatibleAtlasPresentation.{u, v, w} K)).IsInvertedBy
        (chartSectionFunctor (K := K)).rightOp := by
  intro A B f hf
  let e := AlgEquiv.ofBijective (chartSectionPullback f) (chartSectionPullback_bijective f hf)
  change IsIso ((CommAlgCat.isoMk e).hom.op)
  infer_instance

/-- Full chart sections on the analytic localization of compatible atlases. -/
def localizedChartSectionFunctor :
    (LocalizedCategory.{u, v, w} (K := K))ᵒᵖ ⥤ CommAlgCat.{max u w} K :=
  (descend chartSectionFunctor.rightOp chartSectionFunctor_inverts_quasiIsomorphisms).leftOp

@[simp]
theorem localizationFunctor_op_localizedChartSectionFunctor :
    (localizationFunctor (K := K)).op ⋙ localizedChartSectionFunctor = chartSectionFunctor := by
  have h := congrArg Functor.leftOp
    (localizationFunctor_descend (chartSectionFunctor (K := K)).rightOp
      chartSectionFunctor_inverts_quasiIsomorphisms)
  exact h.trans (Functor.rightOp_leftOp_eq _)

@[simp]
theorem localizedChartSectionFunctor_map {A B : CompatibleAtlasPresentation.{u, v, w} K}
    (f : A ⟶ B) :
    localizedChartSectionFunctor.map (localizationFunctor.map f).op = chartSectionFunctor.map f.op :=
  Functor.congr_hom localizationFunctor_op_localizedChartSectionFunctor f.op

end CompatibleAtlasPresentation
end Langlands.Analytic
