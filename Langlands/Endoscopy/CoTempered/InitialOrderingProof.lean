import Langlands.Endoscopy.CoTempered.InitialOrdering
import Langlands.Endoscopy.CoTempered.MixedInducedSum
import Langlands.Endoscopy.Tempered.InductionSplittingProof

/-! # Separating an ordered induction by its residual summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MixedRealization
open scoped Classical

universe g r i o w t v k l s a b

-- Use the same semiring projections as in `Stages.emb` for the tensor products.
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring

namespace InitialOrdering

/-- Index by occurrences, choosing the admissible irreducible model at each
index and transporting both the inclusion and the projection. -/
private theorem residual_summands (H : LocalGroup.{g}) (Y : SmoothRep.{0,g,r} ℂ H.X)
    (D : Tempered.Splitting.{g,r,r,0} Y.representation) :
    ∃ π : D.I → H.Irr.{g,r}, Nonempty (Summands Y.representation
      fun j => (H.model (π j)).representation) := by
  have h (j : D.I) : ∃ σ : H.Irr.{g,r},
      Nonempty ((H.model σ).representation.Equiv (D.rep j)) := by
    let A := SmoothRep.of (D.rep j) (D.adm j).1
    have hi : A.IsIrreducible := D.irr j
    let c := SmoothRep.irreducibleIsoClass A hi
    obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
      c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
    exact ⟨⟨c, isAdmissible_of_equiv e.symm (D.adm j)⟩, ⟨e⟩⟩
  choose π hπ using h
  let e := fun j => (hπ j).some
  refine ⟨π, ⟨{
    inc := fun j => (D.inc j).comp (e j).toIntertwiningMap
    proj := fun j => (e j).symm.toIntertwiningMap.comp (D.proj j)
    retract := ?_
    orthogonal := ?_
    total := ?_ }⟩⟩
  · intro j y
    change (e j).symm (D.proj j (D.inc j (e j y))) = y
    rw [D.retract, Representation.Equiv.symm_apply_apply]
  · intro j k hjk y
    change (e j).symm (D.proj j (D.inc k (e k y))) = 0
    rw [D.orthogonal j k hjk, map_zero]
  · intro y
    change ∑ j, D.inc j (e j ((e j).symm (D.proj j y))) = y
    simp only [Representation.Equiv.apply_symm_apply, D.total]

private theorem positive (H : LocalGroup.{g}) (Y : SmoothRep.{0,g,r} ℂ H.X)
    (finite : Y.HasFiniteLength) {I : Type} [Fintype I] (π : I → H.Irr.{g,r})
    (A : Summands Y.representation fun j => (H.model (π j)).representation) (j : I) :
    0 < SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity
      ⟨Y,finite⟩ (H.model (π j)) := by
  apply (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient _ _
    (π j).val.exists_eq.choose_spec.choose).mpr
  exact SmoothRep.IsQuotient.isSubquotient
    ⟨SmoothRep.ofHom (A.proj j), fun y => ⟨A.inc j y, A.retract j y⟩⟩

open Induction.BinaryTensor

private theorem separate {G M H : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group H] [TopologicalSpace H]
    (P : ParabolicModel G (M × H)) {E : Type r} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ M E)
    {X : Type s} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ H X}
    {J : Type} [Fintype J] {V : J → Type a} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {ρ : ∀ j, Representation ℂ H (V j)} (A : Summands π ρ)
    {U : Type b} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ G U}
    (f : τ.IntertwiningMap (P.ind (external σ π))) (hf : Function.Injective f)
    {n : ℕ} (e : J ≃ Fin n) :
    ∃ q : ∀ j, τ.IntertwiningMap (P.ind (external σ (ρ (e.symm j)))),
      ∀ z, (∀ j, q j z = 0) → z = 0 := by
  refine ⟨fun j => (induceRight P σ (A.proj (e.symm j))).comp f, ?_⟩
  intro z hz
  apply hf
  refine (induceRight_total P σ A (f z)).symm.trans ?_
  rw [map_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hj : induceRight P σ (A.proj j) (f z) = 0 := by
    obtain ⟨l, rfl⟩ := e.symm.surjective j
    exact hz l
  rw [hj, map_zero]

end InitialOrdering

open InitialOrdering

set_option maxHeartbeats 450000 in
theorem initialOrdering : InitialOrderingStatement.{g,r,i,o,w,t,v,k,l} := by
  intro W V _ _ K B Λ S f G P J b y M R
  let H := B.Y.group R.a
  let _ := LocalGroup.isNonarchimedean H
  obtain ⟨D⟩ := Tempered.nonempty_splitting_of_semisimple R.Y R.adm R.finite
    (admissibleUnitarySemisimplicity _ (Aubert.General.compactOpenCofinal_of_nonarchimedean _)
      R.Y R.Y.representation R.adm R.unitary)
  obtain ⟨π, ⟨A⟩⟩ := residual_summands H R.Y D
  let E := Fintype.equivFin D.I
  have step := InitialOrdering.separate (τ := P.representation) (π := R.Y.representation)
    R.L.model (product R.L) A
  obtain ⟨q, hq⟩ := step R.emb R.injective E
  refine ⟨{
    M' := R.M'
    insert := R.insert
    size := Fintype.card D.I
    x := fun j => ⟨R.a, π (E.symm j)⟩
    hit := ?_
    L := fun _ => R.L
    sorted := fun _ => R.sorted
    maps := q
    separate := hq }⟩
  intro j
  rw [R.count]
  exact (positive H R.Y R.finite π A _).ne'

end Langlands.Endoscopy.CoTempered
