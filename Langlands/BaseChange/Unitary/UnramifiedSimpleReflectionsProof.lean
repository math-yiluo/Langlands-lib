import Langlands.BaseChange.Unitary.UnramifiedRootDescent
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflectionsProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleReflections

/-! # The simple roots of the unramified coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

namespace RationalRootModel

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap)

include hν hP in
theorem regularPositive_of_borel : R.IsRegularPositive (D.lattice ν) := by
  intro i
  rw [D.pairing]
  exact (D.indexed_positive ν hν hP i).2

include hν hP in
private theorem index_of_relative_inversion (w : relativeWeylGroup D.splitInclusion)
    {α : characterLattice D.split} (ha : α ∈ relativeInversionSet D.splitInclusion ν w) :
    ∃ i ∈ R.inversions (D.relativeWeylEquiv w), α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i := by
  have haB := (D.mem_borelSplitRoots_iff ν hν hP _).mpr ha.1.1
  have hneg : D.characterCoordinates α
      (R.actLattice (D.relativeWeylEquiv w)⁻¹ (D.lattice ν)) < 0 := by
    have h := D.characterCoordinates_weyl_apply w⁻¹ α (D.lattice ν)
    rw [inv_inv, map_inv, characterCoordinates_apply, D.lattice.symm_apply_apply] at h
    refine h.symm.trans_lt ?_
    have hp := ha.2.2
    rw [map_neg, LinearMap.neg_apply] at hp
    exact neg_pos.mp hp
  have hp := D.regularPositive_of_borel ν hν hP
  rcases (D.positiveRoots_complete _).mp haB with ⟨i, hi⟩ | ⟨i, _, _, hi⟩
  · refine ⟨i, (R.inversion_sign hp _ _).1.mpr ?_, .inl hi⟩
    rwa [hi, D.characterCoordinates_positiveRoots] at hneg
  · refine ⟨i, (R.inversion_sign hp _ _).1.mpr ?_, .inr hi⟩
    rw [← D.characterCoordinates_positiveRoots, ← hi, two_nsmul, map_add, AddMonoidHom.add_apply]
    exact add_neg hneg hneg

include hν hP in
/-- A nonidentity element has a nonempty inversion set in the coordinate system. -/
theorem inversions_nonempty {w : B.W} (hw : w ≠ 1) : (R.inversions w).Nonempty := by
  obtain ⟨v, rfl⟩ := D.relativeWeylEquiv.surjective w
  obtain ⟨_, _, _, cs, hc⟩ := relativeWeylCoxeter k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  have hn : cs.length v ≠ 0 := fun h => hw (by rw [cs.length_eq_zero_iff.mp h, map_one])
  rw [hc.2.2.2.1] at hn
  obtain ⟨α, ha⟩ := Set.nonempty_of_ncard_ne_zero hn
  obtain ⟨i, hi, _⟩ := D.index_of_relative_inversion ν hν hP v ha
  exact ⟨i, hi⟩

include hν hP in
/-- An indexed simple reflection is a Coxeter generator of the relative Weyl group. -/
theorem mem_simpleRelativeReflections {i : Fin R.count} (hi : i ∈ R.simple) :
    D.relativeWeylEquiv.symm (R.reflection i) ∈ simpleRelativeReflections D.splitInclusion ν := by
  obtain ⟨_, _, _, cs, hc⟩ := relativeWeylCoxeter k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  let w := D.relativeWeylEquiv.symm (R.reflection i)
  have he : D.relativeWeylEquiv w = R.reflection i := D.relativeWeylEquiv.apply_symm_apply _
  have hne : w ≠ 1 := by
    intro h
    have hm : i ∈ R.inversions (D.relativeWeylEquiv w) := by rw [he, D.inversions_simple hi]; simp
    have hn := (R.inversion_sign (D.regularPositive_of_borel ν hν hP) _ _).1.mp hm
    rw [h, map_one, inv_one, RootData.actLattice_one] at hn
    exact hn.not_ge (D.regularPositive_of_borel ν hν hP i).le
  have hr {α : characterLattice D.split} (ha : α ∈ relativeInversionSet D.splitInclusion ν w) :
      α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i := by
    obtain ⟨j, hj, hj'⟩ := D.index_of_relative_inversion ν hν hP w ha
    rw [he, D.inversions_simple hi, Finset.mem_singleton] at hj
    exact hj ▸ hj'
  have hsub : (relativeInversionSet D.splitInclusion ν w).Subsingleton := by
    intro α ha β hb
    rcases hr ha with h | h <;> rcases hr hb with h' | h'
    · exact h.trans h'.symm
    · exact (ha.1.2 2 le_rfl _ hb.1.1.1 (h'.trans h.symm)).elim
    · exact (hb.1.2 2 le_rfl _ ha.1.1.1 (h.trans h'.symm)).elim
    · apply D.characterCoordinates.injective
      apply AddMonoidHom.ext
      intro x
      have hh := DFunLike.congr_fun (congrArg D.characterCoordinates (h.trans h'.symm)) x
      rw [two_nsmul, two_nsmul, map_add, map_add, AddMonoidHom.add_apply,
        AddMonoidHom.add_apply] at hh
      omega
  have hlen : cs.length w = 1 := by
    have hn := mt cs.length_eq_zero_iff.mp hne
    rw [hc.2.2.2.1] at hn ⊢
    obtain ⟨α, ha⟩ := Set.nonempty_of_ncard_ne_zero hn
    exact Set.ncard_eq_one.mpr ⟨α, hsub.eq_singleton_of_mem ha⟩
  obtain ⟨a, ha⟩ := cs.length_eq_one_iff.mp hlen
  change w ∈ simpleRelativeReflections D.splitInclusion ν
  rw [ha]
  exact ⟨a.val, a.property, hc.isRelativeReflection_simple a⟩

end RationalRootModel

/-- Inversions, descent and conjugation to a simple root for an unramified root model. -/
theorem unramifiedSimpleReflections (R : RootData T) (M : RationalBorelModel k B)
    (D : RationalRootModel M R) : UnramifiedSimpleReflections R M D := by
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  have hp := D.regularPositive_of_borel ν hν hP
  have : Finite (relativeWeylGroup D.splitInclusion) := (relativeWeylCoxeter k M.group
    M.reductive D.split D.splitInclusion D.isMaximalSplitTorus_splitInclusion ν hν).1
  have : Finite B.W := Finite.of_surjective D.relativeWeylEquiv D.relativeWeylEquiv.surjective
  have hs : ∀ i ∈ R.simple, R.inversions (R.reflection i) = {i} := fun _ hi => D.inversions_simple hi
  refine ⟨hs, fun w hw => R.simple_of_inversions_nonempty hp w
    (D.inversions_nonempty ν hν hP hw), fun i => ?_⟩
  obtain ⟨j, hj, w, hw⟩ := R.exists_simple_transport hp hs i
  exact ⟨j, hj, w, hw, R.transport_coroot (unramifiedRelativeWeylReflections R M D).1 hw⟩

end Langlands.BaseChange.Unitary.PrincipalSeries
