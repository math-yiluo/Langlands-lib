import Langlands.Geometry.Analytic.SemilinearAffinoidProbeComparison
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeRestriction

/-! # Naturality of bounded pullbacks on affinoid probes -/

noncomputable section

open CategoryTheory Set
open Langlands.Analytic.CompatibleAtlasPresentation (localizationFunctor)
open Langlands.Analytic.AffinoidAtlasPresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe

open CompleteUltrametricField
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtend)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota map map_iota)

variable {X : SpaceOverField.{u, v}} {U V W : SemilinearAffinoidProbe X}

local notation "Q" => localizationFunctor (K := X.field.carrier)
local notation "F" => fixedFieldAnalyticInclusion X.field
local notation "U₀" => withField X.field (localizationFunctor.obj U.atlas)
local notation "V₀" => withField X.field (localizationFunctor.obj V.atlas)

/-- The fixed-field pullback at the greatest charts of the two probes. -/
abbrev fixedFieldPullback (m : U.atlas ⟶ V.atlas) :
    BoundedAlgHom X.field V.algebra U.algebra :=
  m.toStrongHom.pullbackAtTop V.chart V.contains U.chart

theorem fixedFieldPullback_id :
    fixedFieldPullback (U := U) (V := U) (𝟙 U.atlas) = BoundedAlgHom.id X.field U.algebra :=
  U.atlas.presentation.atlas.restriction_id U.chart _

theorem fixedFieldPullback_comp (m : U.atlas ⟶ V.atlas) (n : V.atlas ⟶ W.atlas) :
    fixedFieldPullback (U := U) (V := W) (m ≫ n) =
      (fixedFieldPullback (U := U) (V := V) m).comp (fixedFieldPullback (U := V) (V := W) n) :=
  CompatibleStrongHom.comp_pullback m n U.chart V.chart W.chart
    (m.toStrongHom.image_chart_top V.chart V.contains U.chart)
    (n.toStrongHom.image_chart_top W.chart W.contains V.chart) _

/-- The bounded semilinear pullbacks commute with the fixed-field pullback
when their varying-field arrows form a commuting analytic square. -/
theorem boundedPullback_naturality (m : U.atlas ⟶ V.atlas)
    (a : U₀ ⟶ U₀) (b : V₀ ⟶ V₀)
    (h : a ≫ (F).map ((Q).map m) = (F).map ((Q).map m) ≫ b) :
    (U.boundedPullback a).comp (fixedFieldPullback m).toBoundedRingHom =
      (fixedFieldPullback m).toBoundedRingHom.comp (V.boundedPullback b) := by
  obtain ⟨e, f⟩ := a
  obtain ⟨d, g⟩ := b
  have hed : e.unop = d.unop := by
    have hfield := congrArg (fun a => fieldMap a) h
    simp only [fieldMap_comp] at hfield
    change 𝟙 _ ≫ e.unop = d.unop ≫ 𝟙 _ at hfield
    simpa only [Category.id_comp, Category.comp_id] using hfield
  have hed' : e = d := congrArg Quiver.Hom.op hed
  subst d
  let E := compatibleExtend.{u, v} e.unop
  let a₀ := homMk (X := U₀) (Y := U₀) e.unop f
  let b₀ := homMk (X := V₀) (Y := V₀) e.unop g
  let α := U.strongRepresentative a₀
  let β := V.strongRepresentative b₀
  change homMk (X := U₀) (Y := U₀) e.unop f ≫ (F).map ((Q).map m) =
    (F).map ((Q).map m) ≫ homMk (X := V₀) (Y := V₀) e.unop g at h
  rw [homMk_comp_fixedField, fixedField_comp_homMk] at h
  have hfiber := ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h).2
  change f ≫ (localizedExtend e.unop).map ((Q).map m) =
    ((Q).map m ≫ g) ≫ eqToHom _ at hfiber
  have hα : (Q).map α = f := U.localizationFunctor_map_strongRepresentative a₀
  have hβ : (Q).map β = g := V.localizationFunctor_map_strongRepresentative b₀
  have hstrong : α ≫ E.map m = m ≫ β := by
    apply (greatestTargetHomEquiv (A := U.atlas) (B := V.extendedAtlas e.unop)
      V.chart (V.extended_contains e.unop)).injective
    simp only [greatestTargetHomEquiv_apply, Functor.map_comp]
    rw [hα, hβ, ← localizedExtend_map e.unop m]
    simpa only [eqToHom_refl, Category.comp_id] using hfiber
  let ha := U.extended_contains e.unop
  let hb := V.extended_contains e.unop
  have hpullback :
      (α.toStrongHom.pullbackAtTop U.chart ha U.chart).comp
          ((E.map m).toStrongHom.pullbackAtTop V.chart hb U.chart) =
        (fixedFieldPullback m).comp (β.toStrongHom.pullbackAtTop V.chart hb V.chart) := by
    calc
      _ = (α ≫ E.map m).toStrongHom.pullbackAtTop V.chart hb U.chart :=
        (CompatibleStrongHom.comp_pullback α (E.map m) U.chart U.chart V.chart
          (α.toStrongHom.image_chart_top U.chart ha U.chart)
          ((E.map m).toStrongHom.image_chart_top V.chart hb U.chart) _).symm
      _ = (m ≫ β).toStrongHom.pullbackAtTop V.chart hb U.chart :=
        congrArg (fun k => k.toStrongHom.pullbackAtTop V.chart hb U.chart) hstrong
      _ = _ := CompatibleStrongHom.comp_pullback m β U.chart V.chart V.chart
        (m.toStrongHom.image_chart_top V.chart V.contains U.chart)
        (β.toStrongHom.image_chart_top V.chart hb V.chart) _
  let := e.unop.normedAlgebra
  apply BoundedRingHom.ext
  intro s
  have hs := congrArg (fun k => k (iota X.field X.field V.algebra s)) hpullback
  change α.toStrongHom.pullbackAtTop U.chart ha U.chart
      (map X.field X.field (fixedFieldPullback m) (iota X.field X.field V.algebra s)) =
        fixedFieldPullback m (β.toStrongHom.pullbackAtTop V.chart hb V.chart
          (iota X.field X.field V.algebra s)) at hs
  rw [map_iota] at hs
  exact hs

/-- A localized isomorphism between probes lifts to an actual strong
isomorphism of their greatest-chart presentations. -/
def liftProbeIso (i : (Q).obj U.atlas ≅ (Q).obj V.atlas) : U.atlas ≅ V.atlas := by
  let e := greatestTargetHomEquiv (A := U.atlas) (B := V.atlas) V.chart V.contains
  let e' := greatestTargetHomEquiv (A := V.atlas) (B := U.atlas) U.chart U.contains
  let m := e.symm i.hom
  let n := e'.symm i.inv
  have hm : (Q).map m = i.hom :=
    (greatestTargetHomEquiv_apply V.chart V.contains m).symm.trans (e.apply_symm_apply i.hom)
  have hn : (Q).map n = i.inv :=
    (greatestTargetHomEquiv_apply U.chart U.contains n).symm.trans (e'.apply_symm_apply i.inv)
  refine ⟨m, n, ?_, ?_⟩
  · apply (greatestTargetHomEquiv U.chart U.contains).injective
    simp only [greatestTargetHomEquiv_apply, Functor.map_comp, hm, hn, Iso.hom_inv_id]
    exact ((Q).map_id U.atlas).symm
  · apply (greatestTargetHomEquiv V.chart V.contains).injective
    simp only [greatestTargetHomEquiv_apply, Functor.map_comp, hm, hn, Iso.inv_hom_id]
    exact ((Q).map_id V.atlas).symm

theorem localizationFunctor_map_liftProbeIso_hom (i : (Q).obj U.atlas ≅ (Q).obj V.atlas) :
    (Q).map (liftProbeIso (U := U) (V := V) i).hom = i.hom := by
  rw [← greatestTargetHomEquiv_apply V.chart V.contains, liftProbeIso]
  exact Equiv.apply_symm_apply _ _

/-- A spectral bound on the transported section of an isomorphic probe
gives the near-identity test on the original probe. -/
theorem isNearIdentity_of_iso (m : U.atlas ≅ V.atlas)
    (hm : (F).map ((Q).map m.hom) ≫ V.arrow = U.arrow)
    {σ : Aut X} (b : Aut V₀) (hb : b.asIso.hom ≫ V.arrow = V.arrow ≫ σ.asIso.hom)
    (s : U.algebra) {ε : ℝ}
    (h : let t := fixedFieldPullback (U := V) (V := U) m.inv s
      ∀ x : BanachSpectrum V.algebra, x (V.boundedPullback b.asIso.hom t - t) ≤ ε) :
    U.IsNearIdentity σ s ε := by
  let i := (F).mapIso ((Q).mapIso m)
  let a := Aut.of (i ≪≫ b.asIso ≪≫ i.symm)
  have hi : i.hom ≫ V.arrow = U.arrow := hm
  have hi' : i.inv ≫ U.arrow = V.arrow := by rw [← hi, Iso.inv_hom_id_assoc]
  have hab : a.asIso.hom ≫ i.hom = i.hom ≫ b.asIso.hom := by
    change (i.hom ≫ b.asIso.hom ≫ i.inv) ≫ i.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ha : a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom := by
    change (i.hom ≫ b.asIso.hom ≫ i.inv) ≫ U.arrow = _
    rw [Category.assoc, Category.assoc, hi', hb, ← Category.assoc, hi]
  apply U.isNearIdentity_of_boundedPullback a ha
  intro x
  let r := fixedFieldPullback (U := U) (V := V) m.hom
  let t := fixedFieldPullback (U := V) (V := U) m.inv s
  have ht : r t = s := by
    calc
      _ = fixedFieldPullback (U := U) (V := U) (m.hom ≫ m.inv) s :=
        congrArg (fun f : BoundedAlgHom X.field U.algebra U.algebra => f s)
          (fixedFieldPullback_comp (U := U) (V := V) (W := U) m.hom m.inv).symm
      _ = s := by rw [m.hom_inv_id, fixedFieldPullback_id]; rfl
  have hcomm := congrArg (fun f : BoundedRingHom V.algebra U.algebra => f t)
    (boundedPullback_naturality m.hom a.asIso.hom b.asIso.hom hab)
  change U.boundedPullback a.asIso.hom (r t) = r (V.boundedPullback b.asIso.hom t) at hcomm
  rw [← ht, hcomm, ← map_sub]
  exact h (BanachSpectrum.comap r.toBoundedRingHom x)

end Langlands.Analytic.SpaceOverField.SemilinearAffinoidProbe
