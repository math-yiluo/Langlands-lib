import Langlands.Geometry.Analytic.AffinoidClopenPartition
import Langlands.Geometry.Analytic.SemilinearAnalyticContinuity
import Langlands.Geometry.Analytic.SemilinearInducedPoints

/-! # The clopen coset partition of an induced affinoid probe -/

noncomputable section

open CategoryTheory Filter Opposite Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open PresentedAffinoidAlgebra
open PresentedAffinoidAlgebra.InducedAction (correction)

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G] (H : Subgroup G)
  (X : K.CompatibleAnalyticCategory.{u, max z v}) (χ : G →* Aut (op K))

/-- The locally constant copy label on the analytic disjoint union. -/
def pointCoset :
    LocallyConstant (underlyingSpaceFunctor.{u, max z v}.obj (space.{u, v, z} H X χ)) (G ⧸ H) := by
  let : TopologicalSpace (G ⧸ H) := ⊥
  let : DiscreteTopology (G ⧸ H) := discreteTopology_bot _
  let e := copiesHomeomorph.{u, v, z} H X χ
  refine ⟨fun p => (e.symm p).1, (IsLocallyConstant.iff_continuous _).2 ?_⟩
  exact (continuous_sigma fun _ => continuous_const).comp e.symm.continuous

@[simp]
theorem pointCoset_copiesHomeomorph (c : G ⧸ H)
    (x : underlyingSpaceFunctor.{u, max z v}.obj (withField.{u, max z v} K X)) :
    pointCoset H X χ (copiesHomeomorph.{u, v, z} H X χ ⟨c, x⟩) = c :=
  congrArg Sigma.fst ((copiesHomeomorph.{u, v, z} H X χ).symm_apply_apply ⟨c, x⟩)

@[simp]
theorem pointCoset_copy (c : G ⧸ H)
    (x : underlyingSpaceFunctor.{u, max z v}.obj
      (withField.{u, max z v} K (twistedCopies.{u, v, z} H X χ c))) :
    pointCoset H X χ (underlyingMap (copy.{u, v, z} H X χ c) x) = c := by
  let e := TopCat.homeoOfIso (underlyingSpaceFunctor.{u, max z v}.mapIso (twist.{u, v, z} H X χ c))
  obtain ⟨y, rfl⟩ := e.surjective x
  change pointCoset H X χ
    (underlyingSpaceFunctor.{u, max z v}.map (copy H X χ c)
      (underlyingSpaceFunctor.{u, max z v}.map (twist H X χ c).hom y)) = c
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← copiesHomeomorph_apply,
    pointCoset_copiesHomeomorph]

theorem pointCoset_eq_iff_mem_range_copy
    (p : underlyingSpaceFunctor.{u, max z v}.obj (space.{u, v, z} H X χ)) (c : G ⧸ H) :
    pointCoset H X χ p = c ↔ p ∈ range (underlyingMap (copy H X χ c)) := by
  constructor
  · obtain ⟨⟨j, x⟩, rfl⟩ := (copiesHomeomorph.{u, v, z} H X χ).surjective p
    rw [pointCoset_copiesHomeomorph]
    rintro rfl
    refine ⟨underlyingMap (twist H X χ j).hom x, ?_⟩
    change (underlyingSpaceFunctor.{u, max z v}.map (twist H X χ j).hom ≫
      underlyingSpaceFunctor.{u, max z v}.map (copy H X χ j)) x = _
    rw [← Functor.map_comp, copiesHomeomorph_apply]
  · rintro ⟨x, rfl⟩
    exact pointCoset_copy H X χ c x

variable (U : SemilinearAffinoidProbe (space.{u, v, z} H X χ))

/-- The probe's greatest chart followed by its analytic inclusion. -/
def probePoint :
    C(BanachSpectrum U.algebra, underlyingSpaceFunctor.{u, max z v}.obj (space.{u, v, z} H X χ)) :=
  (underlyingMap U.arrow).hom.comp
    ⟨U.atlas.presentation.atlas.chart U.chart, (U.atlas.presentation.atlas.isEmbedding_chart _).continuous⟩

/-- The coset label pulled back to the spectrum of the greatest chart of
an affinoid probe. Its fibres give the represented clopen chart cover. -/
def probeCoset : LocallyConstant (BanachSpectrum U.algebra) (G ⧸ H) where
  toFun x := pointCoset H X χ (probePoint H X χ U x)
  isLocallyConstant := (pointCoset H X χ).isLocallyConstant.comp_continuous
    (probePoint H X χ U).continuous

theorem locus_probeCosetFiber (c : G ⧸ H) :
    (clopenFiberChart (K := K.carrier) (probeCoset H X χ U) c).locus =
      probePoint H X χ U ⁻¹' range (underlyingMap (copy H X χ c)) := by
  rw [locus_clopenFiberChart]
  exact Set.ext fun x => pointCoset_eq_iff_mem_range_copy H X χ _ c

variable (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)

theorem pointCoset_actionMap (g : G)
    (p : underlyingSpaceFunctor.{u, max z v}.obj (space.{u, v, z} H X χ)) :
    pointCoset H X χ (underlyingMap (actionMap H X χ ρ hχ g) p) =
      g • pointCoset H X χ p := by
  obtain ⟨⟨c, x⟩, rfl⟩ := (copiesHomeomorph.{u, v, z} H X χ).surjective p
  change pointCoset H X χ
    (underlyingSpaceFunctor.{u, max z v}.map (actionMap H X χ ρ hχ g)
      (copiesHomeomorph.{u, v, z} H X χ ⟨c, x⟩)) = _
  rw [actionMap_copiesHomeomorph, pointCoset_copiesHomeomorph, pointCoset_copiesHomeomorph]

section Continuity

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Finitely many subgroup neighbourhood tests on the active copies can be
imposed at once, together with stabilization of each copy. -/
theorem eventually_probeCosetCorrections (hH : IsOpen (H : Set G))
    (P : (G ⧸ H) → H → Prop)
    (hP : ∀ c ∈ range (probeCoset H X χ U), ∀ᶠ h in 𝓝 (1 : H), P c h) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ c ∈ range (probeCoset H X χ U),
      g • c = c ∧ P c (correction H g c) :=
  (probeCoset H X χ U).range_finite.eventually_all.2 fun c hc =>
    eventually_cosetCorrection H hH c (hP c hc)

end Continuity

end Langlands.Analytic.SpaceOverField.SemilinearInduction
