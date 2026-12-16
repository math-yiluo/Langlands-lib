import Langlands.Endoscopy.ECR.StableOrbit

/-! # Finite series of fixed constituents and exchanged pairs -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open CategoryTheory Classification BaseChange
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] {θ : MulAut G}

/-- One ordinary irreducible with its induced involution. -/
structure Fixed (θ : MulAut G) where
  rep : SmoothRep.{0,u,v} ℂ G
  adm : rep.IsAdmissible
  simple : rep.IsIrreducible
  twist : TwistedExtension θ rep.representation

/-- An admissible step consisting of an exchanged pair. -/
structure Paired (θ : MulAut G) where
  rep : SmoothRep.{0,u,v} ℂ G
  adm : rep.IsAdmissible
  twist : TwistedExtension θ rep.representation
  pair : twist.Exchange

/-- A series remembers the ordinary and twisted actions on actual successive
subquotients. Each list records occurrences in order of removal. -/
inductive Series : (B : SmoothRep.{0,u,v} ℂ G) → TwistedExtension θ B.representation →
    List (Fixed.{u,v} θ) → List (Paired.{u,v} θ) → Prop where
  | nil {B : SmoothRep.{0,u,v} ℂ G} (A : TwistedExtension θ B.representation)
      (hz : Subsingleton B) : Series B A [] []
  | fixed {B : SmoothRep.{0,u,v} ℂ G} (A : TwistedExtension θ B.representation)
      (S : Subrepresentation B.representation) (hs : A.action S = S)
      (ha : (B.subrepresentation S).IsAdmissible) (hi : S.toRepresentation.IsIrreducible)
      (hc : (B.quotient S).IsAdmissible) {f p}
      (tail : Series (B.quotient S) (A.quotient S hs) f p) :
      Series B A (⟨B.subrepresentation S,ha,hi,A.restrict S hs⟩ :: f) p
  | paired {B : SmoothRep.{0,u,v} ℂ G} (A : TwistedExtension θ B.representation)
      (S : Subrepresentation B.representation) (hs : A.action S = S)
      (ha : (B.subrepresentation S).IsAdmissible) (e : (A.restrict S hs).Exchange)
      (hc : (B.quotient S).IsAdmissible) {f p}
      (tail : Series (B.quotient S) (A.quotient S hs) f p) :
      Series B A f (⟨B.subrepresentation S,ha,A.restrict S hs,e⟩ :: p)

variable {B : SmoothRep.{0,u,v} ℂ G} {A : TwistedExtension θ B.representation}
    {f : List (Fixed.{u,v} θ)} {p : List (Paired.{u,v} θ)}

theorem Series.subquotients (s : Series B A f p) {D : SmoothRep.{0,u,v} ℂ G}
    (q : D ⟶ B) (hq : Function.Surjective (SmoothRep.hom q)) :
    (∀ x ∈ f, SmoothRep.IsSubquotient x.rep D) ∧
    (∀ y ∈ p, SmoothRep.IsSubquotient y.rep D) := by
  induction s with
  | nil => simp
  | @fixed B A S hs ha hi hc f p tail ih =>
    have ht := ih (q ≫ B.mkQ S) ((B.mkQ_surjective S).comp hq)
    refine ⟨?_,ht.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
        (B.subtype S) (B.subtype_injective S) q hq
    · exact ht.1 x h
  | @paired B A S hs ha e hc f p tail ih =>
    have ht := ih (q ≫ B.mkQ S) ((B.mkQ_surjective S).comp hq)
    refine ⟨ht.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
        (B.subtype S) (B.subtype_injective S) q hq
    · exact ht.2 x h

private theorem larger_kernel {Q : SmoothRep.{0,u,v} ℂ G}
    (q : B.representation.IntertwiningMap Q.representation) (hq : Function.Surjective q)
    (S : Subrepresentation Q.representation) (hne : S ≠ ⊥) :
    q.ker < ((SmoothRep.hom (Q.mkQ S)).comp q).ker := by
  apply lt_of_le_not_ge
  · intro x hx
    change q x = 0 at hx
    change S.toSubmodule.mkQ (q x) = 0
    rw [hx,map_zero]
  · intro h
    apply hne
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := hq y
    exact h (show x ∈ ((SmoothRep.hom (Q.mkQ S)).comp q).ker from
      (Submodule.Quotient.mk_eq_zero (p := S.toSubmodule)).mpr hy)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Finite length gives a stable series with involutions on all its factors. -/
theorem exists_series (A : TwistedExtension θ B.representation)
    (hb : B.IsAdmissible) (hf : B.HasFiniteLength) : ∃ f p, Series B A f p := by
  have hcofinal (U : OpenSubgroup G) : ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K,hku,hk,_⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K,hk,hku⟩
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  have hw : WellFounded (fun S T : Subrepresentation B.representation => T < S) :=
    e.dual.toOrderEmbedding.wellFounded (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1.wf
  have aux (R : Subrepresentation B.representation) :
      ∀ (Q : SmoothRep.{0,u,v} ℂ G) (q : B.representation.IntertwiningMap Q.representation),
        Function.Surjective q → q.ker = R → Q.IsAdmissible →
        ∀ T : TwistedExtension θ Q.representation, ∃ f p, Series Q T f p := by
    induction R using hw.induction with
    | h R ih =>
      intro Q q hq hr ha T
      rcases subsingleton_or_nontrivial Q with hz | hn
      · exact ⟨[],[],.nil T hz⟩
      have hfin : Q.HasFiniteLength := hf.of_surjective
        (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ q) hq
      let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
      let : Nontrivial Q.representation.asModule := hn
      obtain ⟨U,hu⟩ := IsAtomic.exists_atom (α := Submodule (MonoidAlgebra ℂ G) Q.representation.asModule)
      let d := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := Q.representation)
      obtain ⟨S,hs,hne,hstep⟩ := T.step_of_atom ((d.symm.isAtom_iff U).mpr hu)
      let i := SmoothRep.hom (Q.subtype S)
      let j := SmoothRep.hom (Q.mkQ S)
      have hex : LinearMap.range i.toLinearMap = LinearMap.ker j.toLinearMap := by
        change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
        rw [Submodule.range_subtype,Submodule.ker_mkQ]
      obtain ⟨hu,hc⟩ := (isAdmissible_iff_of_shortExact hcofinal i j (Q.subtype_injective S)
        (Q.mkQ_surjective S) hex Q.isSmooth).mp ha
      have hlt : R < (j.comp q).ker := hr ▸ larger_kernel (B := B) (Q := Q) q hq S hne
      obtain ⟨f,p,ht⟩ := ih _ hlt (Q.quotient S) (j.comp q) ((Q.mkQ_surjective S).comp hq)
        rfl hc (T.quotient S hs)
      rcases hstep with hi | he
      · exact ⟨_,_,.fixed T S hs hu hi hc ht⟩
      · exact ⟨_,_,.paired T S hs hu (Classical.choice he) hc ht⟩
  exact aux _ B (Representation.IntertwiningMap.id B.representation) Function.surjective_id rfl hb A

end Langlands.Endoscopy.ECR.TwistedExtension
