import Langlands.Endoscopy.SimultaneousTransfer.NormConjugate

/-! # Transport of finite rational orbit representatives in a norm chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace NormData.SameConjugators
variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
  [CharZero F] {N : NormData α θ} {E : Auxiliary θ φ} {d e : N.rows E}
  {p q : Regular α}

/-- Move a finite system of representatives by the same geometric conjugators
that move the distinguished matches to the corresponding rational points. -/
theorem reindex (h : N.SameConjugators (E.project d.val.val) (E.project e.val.val) p.val q.val)
    (R : N.Representatives E d.val) :
    ∃ S : N.Representatives E e.val, ∃ u : ↥R.reps ≃ ↥S.reps,
      ∀ j, jointConjugate α p.val q.val j.val.val (u j).val.val := by
  classical
  obtain ⟨f, hf⟩ := h.exists_locusEquiv (d := d) (e := e)
  obtain ⟨m⟩ := p.property
  obtain ⟨n⟩ := q.property
  let z (j : ↥R.reps) : ↥(N.locus E d.val) := ⟨j.val.val, R.classes.mem j⟩
  let t (j : ↥R.reps) : Regular α := ⟨(f (z j)).val, (f (z j)).property.2.1⟩
  let s := (Set.finite_range t).toFinset
  have hs (x : Regular α) : x ∈ s ↔ ∃ j, t j = x := Set.Finite.mem_toFinset _
  let v (j : ↥R.reps) : ↥s := ⟨t j, (hs _).mpr ⟨j, rfl⟩⟩
  have hv : Function.Bijective v := by
    constructor
    · intro i j hij
      have he : f (z i) = f (z j) := Subtype.ext (congrArg (fun k : ↥s => k.val.val) hij)
      have hz := congrArg Subtype.val (f.injective he)
      exact Subtype.ext (Subtype.ext hz)
    · rintro ⟨x, hx⟩
      obtain ⟨j, rfl⟩ := (hs x).mp hx
      exact ⟨j, rfl⟩
  refine ⟨⟨s, ⟨?_, ?_, ?_⟩⟩, Equiv.ofBijective v hv, fun j => hf (z j)⟩
  · intro k
    obtain ⟨j, rfl⟩ := hv.surjective k
    exact (f (z j)).property
  · intro x hx
    obtain ⟨w, hw⟩ := f.surjective ⟨x, hx⟩
    obtain ⟨j, g, hg, he⟩ := R.classes.covers w.val w.property
    refine ⟨v j, g, hg, ?_⟩
    exact ((h.conjugation_iff m n (hf (z j)) (hf w) g).mp he).trans (congrArg Subtype.val hw)
  · intro k l
    obtain ⟨i, rfl⟩ := hv.surjective k
    obtain ⟨j, rfl⟩ := hv.surjective l
    rintro ⟨g, hg, he⟩
    exact congrArg v (R.classes.separates i j
      ⟨g, hg, (h.conjugation_iff m n (hf (z i)) (hf (z j)) g).mpr he⟩)

/-- For a choice of distinguished regular points indexed by rows, choose representatives
once per row. The comparison starts at the chosen central representatives themselves. -/
theorem reindexRows (R : ∀ b : N.rows E, N.Representatives E b.val)
    (d : N.rows E) (P : N.rows E → Regular α) :
    ∃ S : ∀ b : N.rows E, N.Representatives E b.val,
      ∀ b : N.rows E,
        N.SameConjugators (E.project d.val.val) (E.project b.val.val) (P d).val (P b).val →
        ∃ u : ↥(S d).reps ≃ ↥(S b).reps,
          ∀ j, jointConjugate α (P d).val (P b).val j.val.val (u j).val.val := by
  classical
  let C (b : N.rows E) :=
    N.SameConjugators (E.project d.val.val) (E.project b.val.val) (P d).val (P b).val
  have aux (b : N.rows E) : ∃ S : N.Representatives E b.val, C b →
      ∃ u : ↥(R d).reps ≃ ↥S.reps,
        ∀ j, jointConjugate α (P d).val (P b).val j.val.val (u j).val.val := by
    by_cases h : C b
    · obtain ⟨S, hS⟩ := reindex (d := d) (e := b) h (R d)
      exact ⟨S, fun _ => hS⟩
    · exact ⟨R b, fun hc => (h hc).elim⟩
  choose S hS using aux
  refine ⟨S, fun b h => ?_⟩
  have hd : C d := by
    obtain ⟨x, y, t, _, hp, hδ, _, _⟩ := h
    exact ⟨x, y, t, t, hp, hδ, hp, hδ⟩
  obtain ⟨v, hv⟩ := hS d hd
  obtain ⟨u, hu⟩ := hS b h
  refine ⟨v.symm.trans u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := v.surjective j
  obtain ⟨_, h₁, h₂⟩ := hv i
  have he : (v i).val.val = i.val.val :=
    StableRepresentatives.ext_injective (h₂.symm.trans h₁)
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, he]
  exact hu i

end NormData.SameConjugators
end Langlands.Endoscopy.SimultaneousTransfer
