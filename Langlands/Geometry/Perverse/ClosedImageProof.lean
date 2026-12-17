import Langlands.Geometry.Perverse.ClosedImage
import Langlands.Geometry.Perverse.NonzeroLocus
import Langlands.Geometry.Perverse.SeparatedDirectImageProof
import Langlands.Geometry.Perverse.TStructureProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward

/-! # Closed direct image detected by restriction to the two parts -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Z U : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Supported complexes vanish on an open complement, and conversely. -/
lemma closedSupport_subset_iff [TopologicalSpace.NoetherianSpace U]
    (j : U ⟶ X) [IsOpenImmersion j] (hc : Set.range j.base = (Set.range i.base)ᶜ)
    (K : Db ℓ X) : closedSupport ℓ K ⊆ Set.range i.base ↔ IsZero ((pull ℓ j).obj K) := by
  constructor
  · intro h
    by_contra hz
    obtain ⟨x, hx, hj⟩ := (nonzeroLocus_meets_iff ℓ j K).mpr hz
    rw [hc] at hj
    exact hj (h (subset_closure hx))
  · intro hz
    apply closure_minimal _ i.isClosedEmbedding.isClosed_range
    intro x hx
    by_contra hn
    exact (nonzeroLocus_meets_iff ℓ j K).mp ⟨x, hx, hc.symm ▸ hn⟩ hz

variable (r : PushStable ℓ i)

omit [IsClosedImmersion i] in
lemma isZero_pull_push_of_disjoint (j : U ⟶ X) [IsOpenImmersion j]
    (hd : Disjoint (Set.range j.base) (Set.range i.base)) (K : Db ℓ Z) :
    IsZero ((pull ℓ j).obj ((push ℓ i r).obj K)) := by
  have hz := isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj_of_disjoint
    (Profinite.padicAlgClRingObj ℓ) j i hd K.obj
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact hz.eq_of_src _ _

/-- Direct image along a closed immersion is fully faithful. -/
def fullyFaithfulClosedPush : (push ℓ i r).FullyFaithful := by
  have := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
  exact (pullPush ℓ i r).fullyFaithfulROfIsIsoCounit

variable {F : Type u} [Field F] (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a]

include a in
lemma le_push_closed (K : Db ℓ Z) (n : ℤ) (hK : le ℓ Z n K) :
    le ℓ X n ((push ℓ i r).obj K) := by
  let V : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hc : Set.range V.ι.base = (Set.range i.base)ᶜ := V.range_ι
  have hcover : ∀ x : X, x ∈ Set.range i.base ∨ x ∈ Set.range V.ι.base := by
    rw [hc]
    exact fun x ↦ Classical.em _
  have := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
  apply (le_iff_of_cover ℓ i a V.ι hcover _ n).mpr
  refine ⟨(le ℓ Z n).prop_of_iso (asIso ((pullPush ℓ i r).counit.app K)).symm hK, ?_⟩
  have hz := isZero_pull_push_of_disjoint ℓ i r V.ι (hc.symm ▸ disjoint_compl_left) K
  exact fun x q h ↦ False.elim (h ((stalk ℓ _ x q).map_isZero hz))

include a in
lemma closedBounds : ClosedBounds ℓ i r := by
  intro K n
  have := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
  refine ⟨⟨fun h ↦ (le ℓ Z n).prop_of_iso (asIso ((pullPush ℓ i r).counit.app K))
    (le_pull ℓ i _ n h), le_push_closed ℓ i r a K n⟩, ?_, ge_push ℓ i r K n⟩
  intro h A hA f
  apply ((fullyFaithfulClosedPush ℓ i r).map_bijective A K).1
  have hv := h _ (le_push_closed ℓ i r a A (n - 1) hA)
  exact (hv _).trans (hv _).symm

set_option maxHeartbeats 1000000 in
lemma closedSupport_subset_iff_isIso [TopologicalSpace.NoetherianSpace X] (K : Db ℓ X) :
    closedSupport ℓ K ⊆ Set.range i.base ↔ IsIso ((pullPush ℓ i r).unit.app K) := by
  let V : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hc : Set.range V.ι.base = (Set.range i.base)ᶜ := V.range_ι
  have : TopologicalSpace.NoetherianSpace V.toScheme :=
    V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact V.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hcompl : IsCompl (Set.range i.base) (Set.range V.ι.base) := hc.symm ▸ isCompl_compl
  rw [closedSupport_subset_iff ℓ i V.ι hc K]
  let f := (pullPush ℓ i r).unit.app K
  have hz := isZero_pull_push_of_disjoint ℓ i r V.ι hcompl.disjoint.symm ((pull ℓ i).obj K)
  constructor
  · intro h
    have := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
    have hi : IsIso ((pull ℓ i).map f) := by
      apply (isIso_comp_right_iff _ ((pullPush ℓ i r).counit.app ((pull ℓ i).obj K))).mp
      rw [(pullPush ℓ i r).left_triangle_components K]
      exact inferInstanceAs (IsIso (𝟙 ((pull ℓ i).obj K)))
    have hj := h.isIso hz ((pull ℓ V.ι).map f)
    apply (ObjectProperty.isIso_hom_iff _).mp
    apply (jointlyReflectIsomorphisms_leftDerivedUpperStar_of_isCompl
      (Profinite.padicAlgClRingObj ℓ) i V.ι hcompl).isIso_of_pairFunctor f.hom
    · exact (ObjectProperty.isIso_hom_iff _).mpr hj
    · exact (ObjectProperty.isIso_hom_iff _).mpr hi
  · intro hf
    exact ((pull ℓ V.ι).mapIso (asIso f)).isZero_iff.mpr hz

theorem closedImage : ClosedImageStatement.{u} := by
  intro F _ ℓ _ hne X Z a _ _ i _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  let r := pushStable_of_separated ℓ hne a i
  exact ⟨r, isIso_pullPush_counit ℓ i r (Or.inr inferInstance), closedBounds ℓ i r a,
    closedSupport_subset_iff_isIso ℓ i r⟩

end Langlands.Geometry.Perverse
