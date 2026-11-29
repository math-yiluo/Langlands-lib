import Langlands.Geometry.Analytic.FieldChangingTopChartPullbacks

/-! # The spectral comparison for semilinear affinoid probes -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open CompatibleAtlasPresentation (localizationFunctor)
open AffinoidAtlasPresentation

variable {X : SpaceOverField.{u, v}} (U : SemilinearAffinoidProbe X)

local notation "Y" => withField X.field (localizationFunctor.obj U.atlas)

/-- Affinoid function test using a restriction square and the spectral
bound on the complete greatest-chart algebra. -/
def SpectralNearIdentity (σ : Aut X) (s : U.algebra) (ε : ℝ) : Prop :=
  ∃ a : Aut Y, a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom ∧
    ∀ x : BanachSpectrum U.algebra, x (U.boundedPullback a.asIso.hom s - s) ≤ ε

/-- The bounded pullback acts on the greatest-chart spectrum by the
underlying analytic map, including its scalar projection. -/
theorem boundedPullback_chart (a : Y ⟶ Y) (x : BanachSpectrum U.algebra) :
    U.atlas.presentation.atlas.chart U.chart (BanachSpectrum.comap (U.boundedPullback a) x) =
      underlyingMap a (U.atlas.presentation.atlas.chart U.chart x) :=
  U.topPresentation.fieldChangingPullback_chart U.topPresentation a x

/-- A test on a common quasi-isomorphic representative yields the same
bound for the full pullback on the probe's greatest chart. -/
theorem boundedPullback_of_isNearIdentity {σ : Aut X} {s : U.algebra} {ε : ℝ}
    (h : U.IsNearIdentity σ s ε) : U.SpectralNearIdentity σ s ε := by
  obtain ⟨a, ha, T, q, f, hqIso, hfEq, hq, hf, hb⟩ := h
  refine ⟨a, ha, ?_⟩
  let e := fieldMap a.asIso.hom
  let r := U.strongRepresentative a.asIso.hom
  have he : f = q ≫ r := by
    apply (greatestTargetHomEquiv (B := U.extendedAtlas e) U.chart (U.extended_contains e)).injective
    simp only [greatestTargetHomEquiv_apply, Functor.map_comp]
    rw [U.localizationFunctor_map_strongRepresentative]
    exact hfEq.symm
  subst f
  intro x
  obtain ⟨p, hp⟩ := hqIso.1.surjective (U.atlas.presentation.atlas.chart U.chart x)
  obtain ⟨i, y, rfl⟩ := T.presentation.atlas.exists_mem_range_chart p
  let q' := q.pullback i U.chart (hq i)
  have hy : BanachSpectrum.comap q'.toBoundedRingHom y = x :=
    (U.atlas.presentation.atlas.isEmbedding_chart U.chart).injective
      ((q.toStrongHom.chart_comm i U.chart (hq i) y).trans hp)
  have hcomp := CompatibleStrongHom.comp_pullback q r i U.chart U.chart (hq i)
    (r.toStrongHom.image_chart_top U.chart (U.extended_contains e) U.chart) (hf i)
  change (q ≫ r).pullback i U.chart (hf i) = _ at hcomp
  have hbound := hb i y
  rw [hcomp] at hbound
  change y (q' (U.boundedPullback a.asIso.hom s) - q' s) ≤ ε at hbound
  rw [← map_sub q'.toAlgHom] at hbound
  change BanachSpectrum.comap q'.toBoundedRingHom y (U.boundedPullback a.asIso.hom s - s) ≤ ε at hbound
  rwa [hy] at hbound

theorem isNearIdentity_iff_boundedPullback (σ : Aut X) (s : U.algebra) (ε : ℝ) :
    U.IsNearIdentity σ s ε ↔ U.SpectralNearIdentity σ s ε :=
  ⟨U.boundedPullback_of_isNearIdentity,
    fun ⟨a, ha, h⟩ => U.isNearIdentity_of_boundedPullback a ha h⟩

/-- A probe comparison over an intertwining ambient map transports the
near-identity test for the section pulled back along the inverse comparison. -/
theorem isNearIdentity_of_intertwiningIso {W : SpaceOverField.{u, v}} (V : SemilinearAffinoidProbe W)
    (e : U.topPresentation.overField ≅ V.topPresentation.overField)
    (j : W ⟶ X) (he : e.hom ≫ V.arrow ≫ j = U.arrow)
    (σ : Aut X) (τ : Aut W) (hj : j ≫ σ.asIso.hom = τ.asIso.hom ≫ j)
    (s : U.algebra) {ε : ℝ}
    (h : V.IsNearIdentity τ (V.topPresentation.fieldChangingPullback U.topPresentation e.inv s) ε) :
    U.IsNearIdentity σ s ε := by
  obtain ⟨b, hb, hbound⟩ := V.boundedPullback_of_isNearIdentity h
  let a := Aut.of (e ≪≫ b.asIso ≪≫ e.symm)
  have hcomm : a.asIso.hom ≫ e.hom = e.hom ≫ b.asIso.hom := by
    change (e.hom ≫ b.asIso.hom ≫ e.inv) ≫ e.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ha : a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom := by
    rw [← he, ← Category.assoc a.asIso.hom, hcomm, Category.assoc, ← Category.assoc b.asIso.hom,
      hb, Category.assoc, ← hj]
    simp only [Category.assoc]
  exact U.isNearIdentity_of_boundedPullback a ha
    (U.topPresentation.spectralBound_of_fieldChangingIso V.topPresentation
      e a.asIso.hom b.asIso.hom hcomm s hbound)

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
