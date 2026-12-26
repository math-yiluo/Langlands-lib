import Langlands.Endoscopy.Classification.ConnectedRestriction
import Langlands.Endoscopy.Generic.TableRestrictionProof
import Langlands.Endoscopy.Tempered.ResidualSplittingProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar
import Mathlib.GroupTheory.IndexNormal

/-! # Connected constituents of full even orthogonal occurrences: the proof -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Generic Packet MeasureTheory HarmonicAnalysis
open scoped Classical
universe u v w i g r o b

namespace LocalGroup
variable {L : LocalGroup.{g}}

private theorem memberNonempty (hi : L.identity.toSubgroup.index = 2) (π : L.Irr.{g,r}) :
    Nonempty (L.ConnectedMember π) := by
  have : L.identity.toSubgroup.Normal := Subgroup.normal_of_index_eq_two hi
  have : L.identity.toSubgroup.FiniteIndex := ⟨by omega⟩
  have hirr := π.val.exists_eq.choose_spec.choose
  obtain ⟨T⟩ := (Tempered.residualSplitting L.identity (L.model π).representation
    π.property hirr).2
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero (L.model π).representation hirr
  have ne : Nonempty T.I := by
    by_contra! h
    exact hv (by simpa using (T.total v).symm)
  obtain ⟨j⟩ := ne
  exact ⟨{ V := T.V j, rep := T.rep j, adm := T.adm j, irr := T.irr j, inc := T.inc j,
           inj := Function.LeftInverse.injective (g := T.proj j) (T.retract j) }⟩

private theorem memberUnitary {π : L.Irr.{g,r}} (M : L.ConnectedMember π)
    (hu : L.Unitary π) : IsUnitarizable M.rep := by
  obtain ⟨b⟩ := hu
  have h : IsUnitarizable ((L.model π).representation.comp L.identity.toSubgroup.subtype) :=
    ⟨{ toInnerProductCore := b.toInnerProductCore, invariant := fun x => b.invariant x.val }⟩
  exact h.of_injective M.inc M.inj

private theorem cover (D : L.Reflection) (hi : L.identity.toSubgroup.index = 2) (x : L.X) :
    x ∈ L.identity.toSubgroup ∨ ∃ y : L.identity.toSubgroup, x = D.ε * y := by
  by_cases hx : x ∈ L.identity.toSubgroup
  · exact Or.inl hx
  · exact Or.inr ⟨⟨D.ε * x, (Subgroup.mul_mem_iff_of_index_two hi).mpr
      (iff_of_false D.outside hx)⟩, by change x = D.ε * (D.ε * x); rw [← mul_assoc, D.square, one_mul]⟩

private theorem preserve (D : L.Reflection) (hr : L.haar.Regular) :
    let μ := L.haar.comap ((↑) : L.identity.toSubgroup → L.X)
    MeasurePreserving D.c μ μ := by
  let H := L.identity.toSubgroup
  let μ := L.haar.comap ((↑) : H → L.X)
  have : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  have : μ.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  have : μ.Regular := Measure.Regular.comap' L.haar L.identity.isOpen.isOpenEmbedding_subtypeVal
  apply RankinSelberg.measurePreserving_involutive_automorphism D.c _ μ
  intro y
  apply Subtype.ext
  have e : ∀ z : H, D.ε * (D.ε * (z : L.X)) = z := fun z => by
    rw [← mul_assoc, D.square, one_mul]
  calc
    (D.c (D.c y) : L.X) = D.ε * (D.ε * (D.c (D.c y) : L.X)) := (e _).symm
    _ = (D.ε * (D.c y : L.X)) * D.ε := by rw [← D.commute, mul_assoc]
    _ = y := by rw [← D.commute, mul_assoc, D.square, mul_one]

private abbrev rest (π : L.Irr.{g,r}) : Representation ℂ L.identity.toSubgroup (L.model π) :=
  (L.model π).representation.comp L.identity.toSubgroup.subtype

private theorem restrictTwist {χ : L.X →* ℂˣ}
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ L.identity then 1 else -1)
    {a b : L.Irr.{g,r}} (e : ((L.model a).representation).Equiv
      (twist χ (L.model b).representation)) :
    ∃ E : (rest a).Equiv (rest b), ∀ ε : L.X, ε ∉ L.identity → ∀ v,
      E ((L.model a).representation ε v) = -(L.model b).representation ε (E v) := by
  have h (x : L.X) (v : L.model a) :
      e ((L.model a).representation x v) =
        (if x ∈ L.identity then (1 : ℂ) else -1) • (L.model b).representation x (e v) := by
    rw [← hχ]
    exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' x) v
  refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_, ?_⟩
  · intro y
    refine LinearMap.ext fun v => ?_
    have hy : (y : L.X) ∈ L.identity := y.property
    have hy' := h y v
    rw [ite_eq_left hy, one_smul] at hy'
    exact hy'
  · intro ε hε v
    have ho := h ε v
    rw [ite_eq_right hε, neg_smul, one_smul] at ho
    exact ho

private theorem liftMember {a b : L.Irr.{g,r}} (M : L.ConnectedMember b)
    (E : (rest a).Equiv (rest b)) :
    ∃ e : M.rep.IntertwiningMap (rest a), Function.Injective e :=
  ⟨E.symm.toIntertwiningMap.comp M.inc, E.symm.toLinearEquiv.injective.comp M.inj⟩

private theorem incNonzero {a b : L.Irr.{g,r}} (M : L.ConnectedMember b)
    (e : M.rep.IntertwiningMap (rest a)) (he : Function.Injective e) : e ≠ 0 := by
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero M.rep M.irr
  rintro rfl
  exact hv (he rfl)

end LocalGroup

open LocalGroup PacketTable

set_option maxHeartbeats 1000000 in
theorem connectedRestriction : ConnectedRestrictionStatement.{u,v,w,i,g,r,o,b} := by
  intro W _ _ K B x he hdeg hr ha H _ q hq
  obtain ⟨χ, d, hχ, hd, ⟨a⟩⟩ := ha he
  let L := B.group x
  let F : OrbitFibres (B.packet x) d q := OrbitFibres.ofAction he hq a
  have hi : L.identity.toSubgroup.index = 2 := by
    have h := B.components (B.P x).group (by rw [B.group_eq]; exact hdeg)
    rw [he] at h
    exact h
  refine ⟨d, F, ⟨fun i => (memberNonempty hi _).some⟩, ?_⟩
  intro M
  have anti (b c : L.Irr.{g,r}) (h : b = d.twist c) :
      ∃ E : (rest b).Equiv (rest c), ∀ ε : L.X, ε ∉ L.identity → ∀ v,
        E ((L.model b).representation ε v) = -(L.model c).representation ε (E v) := by
    subst b
    exact restrictTwist hχ (hd c).some
  have incl (i : F.I) (j : F.Fibre i) :
      ∃ e : (M i).rep.IntertwiningMap (rest ((B.packet x).label j.val)),
        Function.Injective e := by
    rcases F.orbit_at i j with hj | hj
    · rw [hj]
      exact ⟨(M i).inc, (M i).inj⟩
    · exact liftMember (M i) (anti _ _ hj).choose
  refine ⟨incl, fun hu i => memberUnitary (M i) (hu _), ?_⟩
  intro D f hf t
  suffices h : RestrictsAt (B.packet x) F.res t (fun i => (M i).trace f) from
    ⟨h, fun s y z hy hz => shiftedTrace F.labels s y z hy hz t _ h⟩
  let G := L.identity.toSubgroup
  let μ := L.haar.comap ((↑) : G → L.X)
  let β := ContinuousMulEquiv.refl G
  have : LocallyCompactSpace G := L.identity.isOpen.locallyCompactSpace
  have : μ.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal G L.identity.isOpen L.haar
  have hm : μ.map β = μ := Measure.map_id
  refine tableRestriction B x μ β hm F.res (Function.RightInverse.surjective F.section_rep)
    (fun i => (M i).rep) (fun i => (M i).adm) (fun i => (M i).irr) f ?_
  intro i
  rw [hm]
  have hp : Hecke.TestFunction.pullback β.symm.toHomeomorph f = f :=
    Hecke.TestFunction.ext fun _ => rfl
  rw [hp]
  refine ⟨fun h => (h he).elim, fun _ =>
    ⟨D.ε, D.c, D.outside, D.square, cover D hi, D.commute, preserve D hr,
      F.injective i, ?_, ?_, Or.inl hf⟩⟩
  · intro j
    obtain ⟨e, h⟩ := incl i j
    exact ⟨e, incNonzero (M i) e h⟩
  · intro j
    obtain ⟨k, hk⟩ := F.closed i j
    have h : (B.packet x).label j.val = d.twist ((B.packet x).label k.val) := by
      rw [hk, d.involutive]
    obtain ⟨E, hE⟩ := anti _ _ h
    exact ⟨k, E, hE D.ε D.outside⟩

end Langlands.Endoscopy.Classification
