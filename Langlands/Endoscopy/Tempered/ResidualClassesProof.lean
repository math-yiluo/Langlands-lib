import Langlands.Endoscopy.Tempered.ResidualClassesStatement
import Langlands.Endoscopy.Tempered.ResidualSplittingProof
import Langlands.Endoscopy.Tempered.ResidualDescentProof
import Langlands.Representation.Character.SeparationProof
import Mathlib.GroupTheory.IndexNormal

/-! # Connected isomorphism classes of residual summands -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o t

/-- Number the equivalence classes of a finite type and choose one member per class. -/
private theorem numberClasses {X : Type*} [Finite X] (E : Setoid X) :
    ∃ (n : ℕ) (tag : X → Fin n) (pick : Fin n → X),
      (∀ d, tag (pick d) = d) ∧ (∀ a, E.r a (pick (tag a))) ∧
      Pairwise fun c d => ¬ E.r (pick c) (pick d) := by
  let _ : Fintype (Quotient E) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient E)
  let tag (a : X) := e (Quotient.mk E a)
  let pick (d : Fin (Fintype.card (Quotient E))) := (e.symm d).out
  have right (d) : tag (pick d) = d := by
    simp only [tag, pick, Quotient.out_eq, e.apply_symm_apply]
  refine ⟨_, tag, pick, right, fun a => ?_, ?_⟩
  · exact Quotient.exact (s := E) (e.injective (right (tag a)).symm)
  · intro c d hcd h
    have ht : tag (pick c) = tag (pick d) := congrArg e (Quotient.sound (s := E) h)
    exact hcd ((right c).symm.trans (ht.trans (right d)))

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

private theorem splitPacket (hdeg : 0 < x.G.degree) (b : (B.packet x).Occ) :
    IsAdmissible (residualRep B x b) ∧ Nonempty (Splitting.{g,r,r,0} (residualRep B x b)) := by
  have hind : (residualGroup B x).index = (B.C.kind (B.P x).group).index :=
    B.components _ (by rw [B.group_eq x]; exact hdeg)
  have small : (residualGroup B x).index = 1 ∨ (residualGroup B x).index = 2 := by
    rw [hind]
    cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]
  have : (residualGroup B x).Normal :=
    small.elim Subgroup.normal_of_index_eq_one Subgroup.normal_of_index_eq_two
  have : (residualGroup B x).FiniteIndex := ⟨by omega⟩
  exact residualSplitting (B.group x).identity (packetRep B x b)
    ((B.packet x).label b).property ((B.packet x).label b).val.exists_eq.choose_spec.choose

private theorem connectedComponent {s : A (B.P x).I} {ε : (B.group x).X}
    (hc : ResidualComponent B x s ε) (z : ConnectedElements B x) :
    ResidualComponent B x z.val 1 := by
  rcases hc with ⟨hk, -⟩ | ⟨hk, hi, ht, ha, χ, e, hχ, he, he2, -⟩
  · exact .inl ⟨hk, rfl⟩
  · exact .inr ⟨hk, hi, ht, ha, χ, e, hχ, he, he2, (ite_eq_left (z.property hk)).symm⟩

/-- Naturality at the identity compares the signs on two equivalent summands. -/
private theorem signOfEquiv (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
    {a b : (B.packet x).Occ} {j : (S a).I} {k : (S b).I}
    (e : ((S a).rep j).Equiv ((S b).rep k)) (z : ConnectedElements B x)
    (hn : ResidualNatural B x z.val 1) : B.sign x a z.val = B.sign x b z.val := by
  have := CharacterSeparation.nontrivial_of_isIrreducible ((S b).irr k)
  obtain ⟨y, hy⟩ := exists_ne (0 : (S b).V k)
  let f := ((S b).inc k).comp (e.toIntertwiningMap.comp ((S a).proj j))
  have h := LinearMap.congr_fun (hn a b f) ((S a).inc j (e.symm y))
  have hp := congrArg (fun v => (S b).proj k v) h
  apply smul_left_injective ℂ hy
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_one, Module.End.one_apply,
    Representation.IntertwiningMap.coe_toLinearMap, f, Representation.IntertwiningMap.comp_apply,
    map_smul, Representation.Equiv.coe_toIntertwiningMap, (S a).retract, (S b).retract,
    Representation.Equiv.apply_symm_apply] using hp

end

/-- The connected signs descend to the finite set of isomorphism classes, and
conjugation by the prescribed component representative fixes each class. -/
theorem residualClasses : ResidualClassesStatement.{u,v,w,i,g,r,o,t} := by
  intro W _ _ K B x hdeg hP hfree s ε hc
  have hadm := fun b => (splitPacket B x hdeg b).1
  refine ⟨hadm, ⟨fun b => (splitPacket B x hdeg b).2.some⟩, ?_⟩
  intro S
  have hf : ∀ a b, (B.packet x).label a = (B.packet x).label b →
      (B.packet x).pairing a = (B.packet x).pairing b :=
    fun _ _ h => congrArg (B.packet x).pairing (hfree h)
  let E : Setoid (Occ S) :=
    { r := fun a b => Nonempty (((S a.1).rep a.2).Equiv ((S b.1).rep b.2))
      iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  obtain ⟨n, num, pick, hpick, hclass, hdistinct⟩ := numberClasses E
  let L : CharacterFamily.{g,0,r} (residualGroup B x) (Fin n) :=
    { V := fun d => (S (pick d).1).V (pick d).2
      rep := fun d => (S (pick d).1).rep (pick d).2
      adm := fun d => (S (pick d).1).adm (pick d).2
      irr := fun d => (S (pick d).1).irr (pick d).2 }
  let tag := fun b (k : (S b).I) => num ⟨b, k⟩
  let label := fun d (z : ConnectedElements B x) => B.sign x (pick d).1 z.val
  have heq : ∀ b k, Nonempty (((S b).rep k).Equiv (L.rep (tag b k))) :=
    fun b k => hclass ⟨b, k⟩
  refine ⟨n, L, tag, label, hdistinct, fun d => ⟨(pick d).1, (pick d).2, hpick d⟩, heq, ?_, ?_⟩
  · intro b k z
    have hn := residualNaturality B x hf z.val 1 (connectedComponent B x hc z)
    exact (signOfEquiv B x S (b := (pick (tag b k)).1) (k := (pick (tag b k)).2)
      (heq b k).some z hn).symm
  · intro θ hθ
    obtain ⟨_, T, _⟩ := residualDescent B x hP hf s ε θ hc hθ hadm S L.rep tag pick heq hpick
    exact fun d => ⟨T d⟩

end Langlands.Endoscopy.Tempered
