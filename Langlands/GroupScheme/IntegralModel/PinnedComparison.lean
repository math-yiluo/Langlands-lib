import Langlands.GroupScheme.IntegralModel.PinnedRealization
import Langlands.GroupScheme.Reductive.AffinePinnedFieldAlignment
import Langlands.GroupScheme.Reductive.AffinePinnedFixedExistence
import Langlands.GroupScheme.Reductive.AffinePinnedIsomorphismTheoremProof
import Langlands.GroupScheme.Reductive.AffinePinnedAutomorphismSplittingGeometry
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # Lifting pinned isomorphisms of field fibres -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.AffinePinnedModel

open CoordinateRootDatum

variable (M N : AffinePinnedModel.{u}) (K : Type u) [Field K]
  [Algebra M.ring K] [Algebra N.ring K]
  (e : (M.fieldPinning K).Iso (N.fieldPinning K))

/-- The contravariant coordinate equivalence induced by a pinned field isomorphism. -/
def pinnedCoordinates : RootPairing.Equiv N.rootDatum M.rootDatum :=
  fieldCoordinateEquiv M N K e.groupIso (CommGroupScheme.groupIso e.torusIso) e.square

theorem pinnedCoordinates_character (m : N.coordinates → ℤ) :
    splitTorus.exponentCharacter (Spec (CommRingCat.of K)) M.coordinates
        ((pinnedCoordinates M N K e).weightMap m) =
      e.torusIso.hom ≫ splitTorus.exponentCharacter (Spec (CommRingCat.of K)) N.coordinates m :=
  fieldCoordinateEquiv_character M N K e.groupIso (CommGroupScheme.groupIso e.torusIso)
    e.square m

theorem pinnedCoordinates_index (a : N.rootIndex) :
    e.indexEquiv ((pinnedCoordinates M N K e).indexEquiv a) = a := by
  apply (N.fieldPinning K).rootDatum.root.injective
  rw [← e.root_eq, characterLattice.congr_apply]
  change e.torusIso.inv ≫ (fieldRealization K M.rootDatum).root _ =
    (fieldRealization K N.rootDatum).root _
  rw [fieldRealization_root, fieldRealization_root, ← RootPairing.Hom.root_weightMap_apply,
    pinnedCoordinates_character, Iso.inv_hom_id_assoc]

theorem pinnedCoordinates_based (a : N.rootIndex) :
    a ∈ N.basis.support ↔ (pinnedCoordinates M N K e).indexEquiv a ∈ M.basis.support := by
  rw [← M.fieldBasis_mem_iff K, ← N.fieldBasis_mem_iff K]
  change a ∈ (N.fieldPinning K).base.support ↔
    (pinnedCoordinates M N K e).indexEquiv a ∈ (M.fieldPinning K).base.support
  rw [e.simple_iff, pinnedCoordinates_index]

/-- A pinned field isomorphism satisfies the affine comparison equations for
the associated integral coordinate equivalence. -/
theorem fieldPinning_isAffineSolution :
    IsAffineSolution (pinnedCoordinates M N K e) (pinnedCoordinates_based M N K e)
      K e.groupIso := by
  refine ⟨⟨CommGroupScheme.groupIso e.torusIso, e.square, ?_⟩, ?_⟩
  · intro U x m
    have ht : (CommGroupScheme.groupIso e.torusIso).hom ≫
        CommGroupScheme.groupHom
          (splitTorus.exponentCharacter (Spec (CommRingCat.of K)) N.coordinates m) =
      CommGroupScheme.groupHom (splitTorus.exponentCharacter (Spec (CommRingCat.of K))
        M.coordinates ((pinnedCoordinates M N K e).weightMap m)) :=
      congrArg CommGroupScheme.groupHom (pinnedCoordinates_character M N K e m).symm
    erw [← splitTorus.pointsEquiv_exponentCharacter,
      Category.assoc, ← Grp.comp_hom_hom, ht, splitTorus.pointsEquiv_exponentCharacter]
  · intro s
    let i := fixedSimpleEquiv (pinnedCoordinates M N K e) (pinnedCoordinates_based M N K e) s
    let a : (M.fieldPinning K).base.support := ⟨i.1, (M.fieldBasis_mem_iff K i).mpr i.2⟩
    let b : (N.fieldPinning K).base.support := ⟨s.1, (N.fieldBasis_mem_iff K s).mpr s.2⟩
    have hab : (⟨e.indexEquiv a, (e.simple_iff a).mp a.property⟩ :
        (N.fieldPinning K).base.support) = b :=
      Subtype.ext (pinnedCoordinates_index M N K e s)
    have hv := e.rootVector_eq a
    rw [hab, M.fieldPinning_rootVector, N.fieldPinning_rootVector] at hv
    exact hv

/-- A pinned field isomorphism lifts to a comparison over any common base
carrying the two affine models and the specified field point. -/
theorem exists_lift_fieldPinning_iso {T : Scheme.{u}} (f : T ⟶ M.base) (g : T ⟶ N.base)
    (q : Spec (CommRingCat.of K) ⟶ T)
    (hf : q ≫ f = algebraBaseMap M.ring K) (hg : q ≫ g = algebraBaseMap N.ring K) :
    ∃ φ : Comparison f g, pullComparisonAlong φ q hf hg = e.groupIso := by
  let θ := pinnedCoordinates M N K e
  let hθ := pinnedCoordinates_based M N K e
  let d := fixedComparison θ hθ affinePinnedIsomorphismTheorem f g
  refine ⟨d.val, ?_⟩
  rw [← FixedComparison.pullAlong_val θ hθ d]
  exact ExistsUnique.unique (existsUnique_affineSolution θ hθ K affinePinnedIsomorphismTheorem)
    ((d.pullAlong θ hθ q hf hg).isAffineSolution θ hθ K) (fieldPinning_isAffineSolution M N K e)

theorem pullComparisonAlong_baseChangeIso (σ : CategoryTheory.Aut M.group)
    {T U : Scheme.{u}} (f : T ⟶ M.base) (q : U ⟶ T) {g : U ⟶ M.base} (hg : q ≫ f = g) :
    pullComparisonAlong ((baseChange f).mapIso σ.asIso) q hg hg =
      (baseChange g).mapIso σ.asIso := by
  subst g
  rw [pullComparisonAlong_rfl, pullComparison_baseChangeIso]

/-- Every pinned automorphism of the field fibre is the base change of
an automorphism of the original affine group. -/
theorem exists_lift_fieldPinning_aut (a : (M.fieldPinning K).Iso (M.fieldPinning K)) :
    ∃ φ : M.group ≅ M.group, (baseChange (algebraBaseMap M.ring K)).mapIso φ = a.groupIso := by
  obtain ⟨ψ, hψ⟩ := M.exists_lift_fieldPinning_iso M K a (𝟙 M.base) (𝟙 M.base)
    (algebraBaseMap M.ring K) (Category.comp_id _) (Category.comp_id _)
  let φ := (baseChangeIdIso M.group).symm ≪≫ ψ ≪≫ baseChangeIdIso M.group
  refine ⟨φ, ?_⟩
  have h := pullComparisonAlong_baseChangeIso M (Aut.of φ) (𝟙 M.base)
    (algebraBaseMap M.ring K) (Category.comp_id _)
  have hφ : (baseChange (𝟙 M.base)).mapIso (Aut.of φ).asIso = ψ :=
    M.identityBaseChange_original ψ
  rw [hφ, hψ] at h
  exact h.symm

end Langlands.GroupScheme.AffinePinnedModel
