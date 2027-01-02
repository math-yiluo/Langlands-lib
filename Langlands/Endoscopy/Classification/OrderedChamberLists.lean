import Langlands.Endoscopy.Classification.OrderedShift
import Langlands.Endoscopy.Classification.OrderedPartition
import Langlands.Endoscopy.Classification.LocalPrincipalChamberProof

/-! # Restriction of occurrence lists to a contracting coset -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open PrincipalCuts SimultaneousTransfer
attribute [local instance high] LocalGroup.conjugation
universe g d

namespace ClassList
variable {T : Type d} (X : ClassList) (U : T → ClassList)

/-- Restrict whole-list equivalences to the active occurrences. When the ambient
slice is empty all fibres can be empty, even with many labels. -/
theorem restrict (e : ∀ t, (U t).Index ≃ X.Index)
    (h : ∀ t j, (U t).meets j ↔ X.meets (e t j))
    (labels : X.Active → Nonempty T ∧ Subsingleton T) :
    ∃ f : (Σ t, (U t).Active) ≃ X.Active, ∀ t j, (f ⟨t,j⟩).val = e t j.val := by
  let f : (Σ t, (U t).Active) → X.Active := fun ⟨t,j⟩ => ⟨e t j.val,(h t j.val).mp j.property⟩
  have inj : Function.Injective f := by
    rintro ⟨t,i⟩ ⟨s,j⟩ hst
    obtain rfl := (labels (f ⟨t,i⟩)).2.allEq t s
    have hij : i = j := Subtype.ext ((e t).injective (congrArg Subtype.val hst))
    rw [hij]
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨t⟩ := (labels i).1
    obtain ⟨j,hj⟩ := (e t).surjective i.val
    refine ⟨⟨t,⟨j,(h t j).mpr (hj.symm ▸ i.property)⟩⟩, Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, fun _ _ => rfl⟩

/-- If every supported list covers exactly the same active occurrences,
two supported labels over a nonempty slice preclude even an unrelated
bijection with the disjoint union. -/
theorem labels_of_equiv (e : ∀ t, (U t).Index ≃ X.Index)
    (h : ∀ t j, (U t).meets j ↔ X.meets (e t j))
    (f : (Σ t, (U t).Active) ≃ X.Active) (i : X.Active) :
    Nonempty T ∧ Subsingleton T := by
  classical
  let b (t : T) : X.Active → (U t).Active :=
    fun j => ⟨(e t).symm j.val,(h t _).mpr (by rw [Equiv.apply_symm_apply]; exact j.property)⟩
  refine ⟨⟨(f.symm i).1⟩,⟨fun t s => ?_⟩⟩
  have inj : Function.Injective (fun j => f ⟨t,b t j⟩) := by
    intro j k hjk
    have he : b t j = b t k := eq_of_heq (Sigma.mk.inj (f.injective hjk)).2
    exact Subtype.ext ((e t).symm.injective (congrArg Subtype.val he))
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj (f ⟨s,b s i⟩)
  exact congrArg Sigma.fst (f.injective hj)

end ClassList

namespace Cut.Slice
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H} (q : C.Slice)

/-- The translated level coset lies in one contracting chamber with constant
Jacobian root. The chamber can be larger than the coset. -/
structure Chamber (D : Set C.M) : Prop where
  central : q.z ∈ Subgroup.center C.M
  contracts : C.descent.Chamber D
  coset : ∀ m, m * q.h⁻¹ ∈ C.descent.level q.K → q.z * m ∈ D ∧
    C.chart.root (q.z * m) = C.chart.root (q.z * q.h)

variable {q} {D : Set C.M} (h : q.Chamber D)
    {R : L.ConjugacyRow} (A : Ambient H R) {S : C.leviGroup.ConjugacyRow} (U : OnLevi C S)

theorem Chamber.of_onRay {φ : HarmonicAnalysis.SchwartzBruhat C.M}
    (hz : q.z ∈ Subgroup.center C.M)
    (hr : C.descent.OnRay q.K φ q.z D) (hf : φ q.h ≠ 0) :
    q.Chamber D :=
  ⟨hz,hr.1,(hr.2 q.h hf).2⟩

/-- The ambient representative corresponds to an extension of the translated
Levi representative in this chamber. -/
def Chamber.Lifts (i : (q.group A).Index) (j : (q.levi U).Index) : Prop :=
  C.descent.InChamber D ⟨q.z,h.central⟩ (A.orbit i) (U.orbit j)

theorem Chamber.lifts_of_translate {i : (q.group A).Index} {j : (q.levi U).Index}
    {y : Orbit (L.acted H) 1}
    (hc : q.z * (U.orbit j).point ∈ D)
    (hx : (A.orbit i).Corresponds (θ := 1) (τ := 1)
      (ContinuousMulEquiv.refl (L.acted H).X) (fun _ => rfl) y)
    (he : C.descent.Extends ((U.orbit j).translate ⟨q.z,h.central⟩) y) :
    h.Lifts A U i j :=
  C.descent.inChamber_of_translate hc hx he

/-- This comparison is per occurrence, without any separation hypothesis
between entries of a list. -/
theorem Chamber.compare {i : (q.group A).Index} {j : (q.levi U).Index}
    (hl : h.Lifts A U i j) :
    ((q.levi U).meets j ↔ (q.group A).meets i) ∧
    ((q.levi U).meets j → q.related A U i j) := by
  obtain ⟨x,y,hx,hy,he,hc⟩ := hl
  have hp := (Descent.chamber C.descent).2 D (C.descent.level q.K) ⟨q.z,h.central⟩ q.h
    (A.orbit i) x (U.orbit j) y h.contracts h.coset hx hy he hc
  refine ⟨⟨?_,?_⟩,hp.2⟩
  · rintro ⟨t,ht⟩
    obtain ⟨g,_,hg⟩ := (hp.1 _ ht).2 ⟨t,trivial,rfl⟩
    exact ⟨g,_,ht,hg.symm⟩
  · rintro ⟨t,m,hm,ht⟩
    obtain ⟨g,_,hg⟩ := (hp.1 m hm).1 ⟨t,trivial,ht.symm⟩
    exact ⟨g,hg.symm ▸ hm⟩

end Cut.Slice
end Langlands.Endoscopy.Classification.LocalGroup
