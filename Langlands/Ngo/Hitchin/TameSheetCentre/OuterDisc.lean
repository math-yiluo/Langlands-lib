import Langlands.GroupScheme.Torus.StrictHenselianRelativeSplit
import Langlands.GroupScheme.GenericKernelTorsionTriviality
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.Ngo.Hitchin.ComponentDeck

/-! # Extending a chosen outer lift on a disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F]
local notation "D" => Spec (CommRingCat.of (PowerSeries k))

private theorem connected_disc_iso {Y : Scheme.{u}} [ConnectedSpace Y]
    (p : Y ⟶ D) [IsFinite p] [Etale p] : IsIso p := by
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries k)) :=
    IsAlgClosed.of_ringEquiv k _ PowerSeries.residueFieldOfPowerSeries.symm
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hp : IsLocalRing.closedPoint (PowerSeries k) ∈ Set.range p :=
    (IsLocalRing.specializes_closedPoint (p y)).mem_closed p.isClosedMap.isClosed_range ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := exists_section_of_etale_of_isSepClosed (PowerSeries k) p hp
  have : IsOpenImmersion s := isOpenImmersion_of_etale_section p s hs
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp _ p
  have hr : IsClopen (Set.range s) := ⟨s.isClosedEmbedding.isClosed_range,
    s.isOpenEmbedding.isOpen_range⟩
  have : Epi s.base := (TopCat.epi_iff_surjective _).mpr
    (Set.range_eq_univ.mp (hr.eq_univ (Set.range_nonempty s)))
  have : IsIso s := IsOpenImmersion.isIso s
  have : IsIso (s ≫ p) := by rw [hs]; infer_instance
  exact IsIso.of_isIso_comp_left s p

private lemma extend_in_disc {Y : Scheme.{u}} (p : Y ⟶ D) [IsFinite p] [Etale p]
    (z : Spec (.of F) ⟶ Y) : ∃ s : D ⟶ Y, s ≫ p = 𝟙 _ ∧ (z ≫ p) ≫ s = z := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  let y := z (IsLocalRing.closedPoint F)
  let i := ComponentDeck.inclusion y
  have : IsClosedImmersion i := ComponentDeck.closed y
  let q := i ≫ p
  have : IsIso q := connected_disc_iso q
  have hz : ComponentDeck.mark z ≫ i = z := ComponentDeck.mark_inclusion z
  refine ⟨inv q ≫ i, (Category.assoc _ _ _).trans (IsIso.inv_hom_id q), ?_⟩
  have he : z ≫ p = ComponentDeck.mark z ≫ q :=
    (congrArg (· ≫ p) hz.symm).trans (Category.assoc _ _ _)
  rw [he, Category.assoc, IsIso.hom_inv_id_assoc, hz]

/-- An outer lift after passage to any field on the disc comes from a lift over the disc. -/
theorem extend_outer_disc {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] [Etale p]
    (b : D ⟶ X) (t : Spec (.of F) ⟶ D) (w : Spec (.of F) ⟶ Y) (hw : w ≫ p = t ≫ b) :
    ∃ v : D ⟶ Y, v ≫ p = b ∧ w = t ≫ v := by
  let z := pullback.lift w t hw
  obtain ⟨s, hs, he⟩ := extend_in_disc (pullback.snd p b) z
  refine ⟨s ≫ pullback.fst p b, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · rw [show z ≫ pullback.snd p b = t from pullback.lift_snd _ _ _] at he
    rw [← Category.assoc, he]
    exact (pullback.lift_fst _ _ _).symm

end Langlands.Ngo.Hitchin
