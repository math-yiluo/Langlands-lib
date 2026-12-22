import Langlands.Endoscopy.CoTempered.JacquetInsertion

/-! # Realizing the prescribed irreducible at the head of an ordered induction

This file proves `JacquetInsertionStatement`, the insertion step used in §§7.4–7.5 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3). A simple subobject of
the last induction is dualized, the removed segments are moved into standard order by
`NegativePacking.Line.order`, and the uniqueness of the standard head identifies the
subobject with the larger irreducible. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.NegativePacking JacquetSegments
open SmoothRep JacquetInsertion
universe g r l a v

namespace JacquetInsertion
variable {Λ : Type l} {G : LocalGroup.{g}}

private theorem below_hnt {ρ δ : Λ} {d : ℕ} {m : HalfMultisegment Λ}
    (h : Below ρ d m) (hn : δ ≠ ρ) (b n : ℕ+) : Below ρ d (m.hnt δ b n) := by
  intro j hj hs
  rcases Multiset.mem_add.mp hj with hj | hj
  · exact h j hj hs
  · simp only [HalfMultisegment.doubled, two_nsmul, Multiset.mem_add, or_self,
      Multiset.mem_map] at hj
    obtain ⟨i,_,rfl⟩ := hj
    exact (hn hs).elim

private theorem front_eq (ρ : Λ) (d k s : ℕ) :
    (front ρ d k s : Multiset (HalfSegment Λ)) = removed ρ d k s := by
  rw [front, ← Multiset.coe_add]
  rfl

private theorem front_lo {ρ : Λ} {d k s : ℕ} (b : HalfSegment Λ) (hb : b ∈ front ρ d k s) :
    (halfLine ρ).same b ∧ (halfLine ρ).lo b = (((d : ℤ) - 1 : ℤ) : ℝ) / 2 := by
  have h := Multiset.mem_coe.mpr hb
  rw [front_eq, removed] at h
  rcases Multiset.mem_add.mp h with h | h
  · obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp h
    exact ⟨rfl,(endpoints _ _ _).1⟩
  · obtain rfl := Multiset.mem_singleton.mp h
    exact ⟨rfl,(endpoints _ _ _).1⟩

private theorem head_eq {π z : G.Irr.{g,r}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G.X V} (h : HasHead σ π)
    (q : σ.IntertwiningMap (G.model z).representation) (hq : Function.Surjective q) : π = z := by
  obtain ⟨p,hp,hk⟩ := h
  obtain ⟨hπ,eπ⟩ := π.val.exists_eq.choose_spec
  obtain ⟨hz,ez⟩ := z.val.exists_eq.choose_spec
  let _ : (G.model π).representation.IsIrreducible := hπ
  let _ : (G.model z).representation.IsIrreducible := hz
  have ker := (hk _ hz q hq).symm.le
  let j := p.toLinearMap.liftOfSurjective hp ⟨q.toLinearMap,ker⟩
  have hj (x) : j (p x) = q x := LinearMap.equivOfSurjective_apply hp ker
  let f : (G.model π).representation.IntertwiningMap (G.model z).representation :=
    { toLinearMap := j
      isIntertwining' := fun u => LinearMap.ext fun y => by
        obtain ⟨x,rfl⟩ := hp y
        change j ((G.model π).representation u (p x)) = (G.model z).representation u (j (p x))
        rw [← p.isIntertwining σ _ u x, hj, hj, q.isIntertwining] }
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨p x,hj x⟩
  have ne : f ≠ 0 := by
    let _ : Nontrivial (G.model z) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.X)
      (G.model z).representation.asModule
    obtain ⟨y,hy⟩ := exists_ne (0 : G.model z)
    obtain ⟨x,rfl⟩ := hs y
    intro he
    exact hy (DFunLike.congr_fun he x)
  have bij := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right ne
  exact Subtype.ext (eπ.symm.trans ((irreducibleIsoClass_eq_of_equiv hπ hz (f.ofBijective bij)).trans ez))

private theorem down (Y : ℕ → SmoothRep.{0,g,a} ℂ G.X) (s : ℕ)
    (step : ∀ i, i < s → ∃ f : (Y (i+1)).representation.IntertwiningMap (Y i).representation,
      Function.Injective f) (z : G.Irr.{g,r})
    (f : (G.model z).representation.IntertwiningMap (Y s).representation) (hf : Function.Injective f) :
    ∃ i : (G.model z).representation.IntertwiningMap (Y 0).representation, Function.Injective i := by
  induction s with
  | zero => exact ⟨f,hf⟩
  | succ s ih =>
    obtain ⟨j,hj⟩ := step s (Nat.lt_succ_self _)
    exact ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) (j.comp f) (hj.comp hf)

end JacquetInsertion

set_option maxHeartbeats 600000 in
/-- The larger highly non-tempered irreducible embeds into the first induction `M.Y 0`
of any model with the smaller irreducible as tail. -/
theorem jacquetInsertion : JacquetInsertionStatement.{g,r,l,a,v} := by
  intro Λ S G G' K π π' τ m ρ δ d k s b n _ _ diff below big small M
  rw [JacquetSegments.hnt (ρ := ρ) (d := d) (k := k) (s := s) (m' := m) rfl] at big
  obtain ⟨_,_,L,hl,head⟩ := big
  obtain ⟨_,_,P,hp,q,hq,_⟩ := small
  obtain ⟨z,i,ne⟩ := M.socle
  let _ : (G.model z).representation.IsIrreducible := z.val.exists_eq.choose_spec.choose
  have hi := (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right ne
  obtain ⟨e⟩ := M.fixed z
  obtain ⟨j,hj⟩ := M.induce P hp q hq
  have onto : Onto z (M.C (front ρ d k s ++ List.ofFn P.seg)) := by
    have hs := contragredientMap_surjective_of_injective_of_compact_cofinal
      (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal G.X)
      (G.model z).isSmooth (M.Y s).isSmooth i hi
    exact ⟨e.toIntertwiningMap.comp ((pullbackMap M.θ (contragredientMap i)).comp j),
      e.surjective.comp (hs.comp hj)⟩
  have he : (halfLine ρ).Exchanges (fun l => Onto z (M.C l)) := by
    intro b c h u v
    obtain ⟨e⟩ := M.swap b c h u v
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q.comp e.symm.toIntertwiningMap, hq.comp e.symm.surjective⟩
    · rintro ⟨q,hq⟩
      exact ⟨q.comp e.toIntertwiningMap, hq.comp e.surjective⟩
  have enum : (List.ofFn P.seg : Multiset (HalfSegment Λ)) = m.hnt δ b n :=
    (Fin.univ_val_map P.seg).symm.trans P.enum
  obtain ⟨l,el,ol,u,hu⟩ := Line.order he ((ordered_iff ρ P.seg).mpr hp)
    (front_lo (ρ := ρ) (d := d) (k := k) (s := s))
    (fun x hx => below_hnt below diff b n x (enum ▸ Multiset.mem_coe.mpr hx)) [] onto
  rw [← Multiset.coe_add, front_eq, enum, add_comm] at el
  obtain ⟨E⟩ := M.standard l el ol L hl
  have hπ := head_eq head (u.comp E.symm.toIntertwiningMap) (hu.comp E.symm.surjective)
  subst z
  exact down M.Y s M.step π i hi

end Langlands.Endoscopy.CoTempered
