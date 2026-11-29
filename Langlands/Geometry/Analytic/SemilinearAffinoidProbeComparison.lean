import Langlands.Geometry.Analytic.LocalizedSaturationEquivalence
import Langlands.Geometry.Analytic.SemilinearAnalyticContinuity
import Langlands.Geometry.Analytic.TopChartSpectralTests

/-! # Greatest-chart pullbacks for semilinear affinoid probes -/

noncomputable section

open CategoryTheory Set
open Langlands.Analytic.CompatibleAtlasPresentation
open Langlands.Analytic.AffinoidAtlasPresentation.StrongHom

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtend)
open IndexedAffinoidAtlas.GroundFieldExtension (range_chart_subset_iff)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota)

private theorem range_eq_univ_of_greatestChart
    {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})
    (t : A.presentation.atlas.Index)
    (ht : ∀ i, range (A.presentation.atlas.chart i) ⊆ range (A.presentation.atlas.chart t)) :
    range (A.presentation.atlas.chart t) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := A.presentation.atlas.exists_mem_range_chart x
  exact ht i hi

set_option maxHeartbeats 800000 in
/-- Localization gives a bijection on maps into a compatible presentation
with a greatest chart. -/
def greatestTargetHomEquiv
    {K : CompleteUltrametricField.{u}} {A B : K.CompatibleCategory.{u, v}}
    (t : B.presentation.atlas.Index)
    (ht : ∀ i, range (B.presentation.atlas.chart i) ⊆ range (B.presentation.atlas.chart t)) :
    (A ⟶ B) ≃ (localizationFunctor.obj A ⟶ localizationFunctor.obj B) := by
  let t' := B.presentation.atlas.originalSaturatedIndex t
  have ht' : ∀ i, range ((saturationFunctor.obj B).presentation.atlas.chart i) ⊆
      range ((saturationFunctor.obj B).presentation.atlas.chart t') := by
    intro i
    change range (B.presentation.atlas.saturatedAtlas.chart i) ⊆
      range (B.presentation.atlas.saturatedAtlas.chart (B.presentation.atlas.originalSaturatedIndex t))
    rw [B.presentation.atlas.saturatedAtlas_original_range t, range_eq_univ_of_greatestChart B t ht]
    exact subset_univ _
  let s := Functor.FullyFaithful.ofFullyFaithful
    (saturationFunctor (K := K.carrier) : K.CompatibleCategory.{u, v} ⥤ _)
  let l := Functor.FullyFaithful.ofFullyFaithful
    (localizedSaturationFunctor (K := K.carrier) : K.CompatibleAnalyticCategory.{u, v} ⥤ _)
  let e := l.homEquiv (X := localizationFunctor.obj A) (Y := localizationFunctor.obj B)
  exact s.homEquiv.trans
    ((SaturatedAtlasPresentation.localizedTopTargetHomEquiv t' ht').trans e.symm)

theorem greatestTargetHomEquiv_apply
    {K : CompleteUltrametricField.{u}} {A B : K.CompatibleCategory.{u, v}}
    (t : B.presentation.atlas.Index)
    (ht : ∀ i, range (B.presentation.atlas.chart i) ⊆ range (B.presentation.atlas.chart t))
    (f : A ⟶ B) :
    greatestTargetHomEquiv t ht f = localizationFunctor.map f := by
  apply localizedSaturationFunctor.map_injective
  simp only [greatestTargetHomEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Functor.FullyFaithful.map_preimage,
    SaturatedAtlasPresentation.localizedTopTargetHomEquiv_apply, localizedSaturationFunctor_map]

namespace SemilinearAffinoidProbe

variable {X : SpaceOverField.{u, v}} (U : SemilinearAffinoidProbe X)

local notation "U₀" => withField X.field (localizationFunctor.obj U.atlas)

/-- The scalar-extended presentation of a probe, with the same chart indices. -/
abbrev extendedAtlas (e : X.field ⟶ X.field) : X.field.CompatibleCategory.{u, v} :=
  (compatibleExtend e).obj U.atlas

/-- The greatest chart remains greatest after scalar extension. -/
theorem extended_contains (e : X.field ⟶ X.field)
    (i : (U.extendedAtlas e).presentation.atlas.Index) :
    range ((U.extendedAtlas e).presentation.atlas.chart i) ⊆
      range ((U.extendedAtlas e).presentation.atlas.chart U.chart) := by
  let := e.normedAlgebra
  exact (range_chart_subset_iff X.field X.field U.atlas.presentation.atlas i U.chart).2 (U.contains i)

/-- Recover the actual strong representative of the restricted semilinear
map into the scalar extension of the greatest-chart presentation. -/
def strongRepresentative (a : U₀ ⟶ U₀) : U.atlas ⟶ U.extendedAtlas a.base.unop :=
  (greatestTargetHomEquiv (A := U.atlas) (B := U.extendedAtlas a.base.unop)
    U.chart (U.extended_contains a.base.unop)).symm (analyticMap (X := U₀) (Y := U₀) a)

@[simp]
theorem localizationFunctor_map_strongRepresentative (a : U₀ ⟶ U₀) :
    localizationFunctor.map (U.strongRepresentative a) = analyticMap (X := U₀) (Y := U₀) a := by
  rw [← greatestTargetHomEquiv_apply (B := U.extendedAtlas a.base.unop)
    U.chart (U.extended_contains a.base.unop), strongRepresentative, Equiv.apply_symm_apply]

/-- The bounded semilinear pullback on the full section algebra of the
probe, using the scalar embedding followed by the greatest-chart pullback. -/
def boundedPullback (a : U₀ ⟶ U₀) : BoundedRingHom U.algebra U.algebra :=
  letI := a.base.unop.normedAlgebra
  ((U.strongRepresentative a).toStrongHom.pullbackAtTop U.chart
    (U.extended_contains a.base.unop) U.chart).toBoundedRingHom.comp
      (iota X.field X.field U.algebra).toBoundedRingHom

/-- A restriction square and a bound on the full section algebra give the
semilinear near-identity test on every chart of the probe. -/
theorem isNearIdentity_of_boundedPullback (a : Aut U₀) {σ : Aut X} {s : U.algebra} {ε : ℝ}
    (ha : a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom)
    (h : ∀ x : BanachSpectrum U.algebra, x (U.boundedPullback a.asIso.hom s - s) ≤ ε) :
    U.IsNearIdentity σ s ε := by
  let e := fieldMap a.asIso.hom
  let := e.normedAlgebra
  let f := U.strongRepresentative a.asIso.hom
  let hf := f.toStrongHom.image_chart_top U.chart (U.extended_contains e)
  have hq (i : U.atlas.presentation.atlas.Index) :
      (𝟙 U.atlas : U.atlas ⟶ U.atlas).baseMap '' range (U.atlas.presentation.atlas.chart i) ⊆
        range (U.atlas.presentation.atlas.chart U.chart) := by
    change id '' range (U.atlas.presentation.atlas.chart i) ⊆
      range (U.atlas.presentation.atlas.chart U.chart)
    simpa only [image_id] using U.contains i
  refine ⟨a, ha, U.atlas, 𝟙 _, f, ?_, ?_, hq, hf, ?_⟩
  · exact (quasiIsomorphisms (K := X.field.carrier)).id_mem U.atlas
  · calc
      _ = 𝟙 (localizationFunctor.obj U.atlas) ≫ analyticMap a.asIso.hom :=
        congrArg (fun g : localizationFunctor.obj U.atlas ⟶ localizationFunctor.obj U.atlas =>
          g ≫ analyticMap a.asIso.hom)
          (localizationFunctor.map_id U.atlas)
      _ = _ := (Category.id_comp _).trans
        (U.localizationFunctor_map_strongRepresentative a.asIso.hom).symm
  · intro i x
    let r := U.atlas.presentation.atlas.restriction i U.chart (U.contains i)
    have hcomm := f.toStrongHom.restriction_comp_pullbackAtTop U.chart
      (U.extended_contains e) i U.chart (U.contains i)
    change x (f.toStrongHom.pullbackAtTop U.chart (U.extended_contains e) i
      (iota X.field X.field U.algebra s) - r s) ≤ ε
    rw [← hcomm]
    change x (r (U.boundedPullback a.asIso.hom s) - r s) ≤ ε
    rw [← map_sub]
    exact h (BanachSpectrum.comap r.toBoundedRingHom x)

end SemilinearAffinoidProbe
end Langlands.Analytic.SpaceOverField
