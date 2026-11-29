import Langlands.Geometry.Analytic.SemilinearAffinoidProbeTest
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeRestriction

/-! # Locality of the full semilinear affinoid function test -/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open TopChartPresentation (fieldChangingPullback_comp)

variable {X : SpaceOverField.{u, v}}

/-- An actual family of probes over a probe that covers its points. -/
structure Cover (U : SemilinearAffinoidProbe X) (I : Type z) where
  obj : I → SemilinearAffinoidProbe X
  inclusion : ∀ i, (obj i).topPresentation.overField ⟶ U.topPresentation.overField
  comm : ∀ i, inclusion i ≫ U.arrow = (obj i).arrow
  jointly_surjective : ∀ x : underlyingSpaceFunctor.obj U.topPresentation.overField,
    ∃ (i : I) (y : underlyingSpaceFunctor.obj (obj i).topPresentation.overField),
      underlyingMap (inclusion i) y = x

namespace Cover

variable {U : SemilinearAffinoidProbe X} {I : Type z} (C : Cover U I)

/-- An isomorphism over the ambient space carries a probe cover to a cover
of its target. -/
def transport {V : SemilinearAffinoidProbe X}
    (e : U.topPresentation.overField ≅ V.topPresentation.overField)
    (he : e.hom ≫ V.arrow = U.arrow) : Cover V I where
  obj := C.obj
  inclusion i := C.inclusion i ≫ e.hom
  comm i := by rw [Category.assoc, he, C.comm]
  jointly_surjective x := by
    let h := TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso e)
    obtain ⟨y, rfl⟩ := h.surjective x
    obtain ⟨i, z, hz⟩ := C.jointly_surjective y
    refine ⟨i, z, ?_⟩
    change (underlyingSpaceFunctor.map (C.inclusion i ≫ e.hom)) z = _
    rw [Functor.map_comp, ConcreteCategory.comp_apply, show
      underlyingSpaceFunctor.map (C.inclusion i) z = y from hz]
    rfl

/-- The bounded restriction on the full chart section algebras. -/
def sectionRestriction (i : I) : BoundedRingHom U.algebra (C.obj i).algebra :=
  (C.obj i).topPresentation.fieldChangingPullback U.topPresentation (C.inclusion i)

theorem range_arrow_eq_iUnion :
    range (underlyingMap U.arrow) = ⋃ i, range (underlyingMap (C.obj i).arrow) := by
  have hc (i : I) (y : underlyingSpaceFunctor.obj (C.obj i).topPresentation.overField) :
      underlyingMap U.arrow (underlyingMap (C.inclusion i) y) = underlyingMap (C.obj i).arrow y := by
    have h := congrArg (fun f => underlyingSpaceFunctor.map f) (C.comm i)
    rw [Functor.map_comp] at h
    exact congrArg (fun f : _ ⟶ underlyingSpaceFunctor.obj X => f y) h
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := C.jointly_surjective y
    exact mem_iUnion.mpr ⟨i, z, (hc i z).symm⟩
  · intro hx
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hx
    exact ⟨underlyingMap (C.inclusion i) y, hc i y⟩

theorem spectrum_jointly_surjective (x : BanachSpectrum U.algebra) :
    ∃ (i : I) (y : BanachSpectrum (C.obj i).algebra),
      BanachSpectrum.comap (C.sectionRestriction i) y = x := by
  obtain ⟨i, z, hz⟩ := C.jointly_surjective (U.atlas.presentation.atlas.chart U.chart x)
  obtain ⟨y, rfl⟩ := (C.obj i).topPresentation.topChart_surjective z
  refine ⟨i, y, (U.atlas.presentation.atlas.isEmbedding_chart U.chart).injective ?_⟩
  exact ((C.obj i).topPresentation.fieldChangingPullback_chart U.topPresentation
    (C.inclusion i) y).trans hz

/-- When every piece passes its test for the restricted section, the
original probe passes the test for the full section at the same bound. -/
theorem isNearIdentity (σ : Aut X) (s : U.algebra) (ε : ℝ)
    (h : ∀ i, (C.obj i).IsNearIdentity σ (C.sectionRestriction i s) ε) :
    U.IsNearIdentity σ s ε := by
  have hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow) := by
    rw [C.range_arrow_eq_iUnion, image_iUnion]
    exact iUnion_congr fun i => (C.obj i).image_eq_of_isNearIdentity (h i)
  let a := U.restriction σ hσ
  have ha := U.restriction_comm σ hσ
  apply U.isNearIdentity_of_boundedPullback a ha
  intro x
  obtain ⟨i, y, rfl⟩ := C.spectrum_jointly_surjective x
  let V := C.obj i
  let r := C.sectionRestriction i
  obtain ⟨b, hb, hbound⟩ := V.boundedPullback_of_isNearIdentity (h i)
  have := U.mono_arrow
  have hcomm : C.inclusion i ≫ a.asIso.hom = b.asIso.hom ≫ C.inclusion i := by
    apply (cancel_mono U.arrow).mp
    rw [Category.assoc, Category.assoc, ha, ← Category.assoc (C.inclusion i),
      C.comm, hb]
  have hp := (fieldChangingPullback_comp V.topPresentation U.topPresentation U.topPresentation
    (C.inclusion i) a.asIso.hom).symm.trans
      ((congrArg (V.topPresentation.fieldChangingPullback U.topPresentation) hcomm).trans
        (fieldChangingPullback_comp V.topPresentation V.topPresentation U.topPresentation
          b.asIso.hom (C.inclusion i)))
  have heq : r (U.boundedPullback a.asIso.hom s) = V.boundedPullback b.asIso.hom (r s) :=
    congrArg (fun p : BoundedRingHom U.algebra V.algebra => p s) hp
  change y (r.toRingHom (U.boundedPullback a.asIso.hom s - s)) ≤ ε
  rw [map_sub r.toRingHom, heq]
  exact hbound y

/-- Finitely many eventual tests on the pieces imply the eventual test
on the covered probe. -/
theorem eventually_isNearIdentity [Finite I] {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* Aut X) (s : U.algebra) (ε : ℝ)
    (h : ∀ i, ∀ᶠ g in 𝓝 (1 : G), (C.obj i).IsNearIdentity (ρ g) (C.sectionRestriction i s) ε) :
    ∀ᶠ g in 𝓝 (1 : G), U.IsNearIdentity (ρ g) s ε :=
  (Filter.eventually_all.mpr h).mono fun g hg => C.isNearIdentity (ρ g) s ε hg

end Cover

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
