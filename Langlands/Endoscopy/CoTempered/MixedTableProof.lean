import Langlands.Endoscopy.CoTempered.MixedTable

/-! # Restriction and non-tempered constituents on the two packets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MixedEndpoint
open scoped Classical
universe t v k i g r o a w
namespace MixedTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
  {X Y : Key K} {D : TableLabels B W}

private theorem Fiber.gen (E : Fiber D X) (j : (B.packet X).Occ) (i : (B.P X).I) :
    TableOcc.gen D (E.occ j) (D.label X i).1 (D.label X i).2 = B.sign X j (e i) := by
  apply TableOcc.gen_of_label
  intro k k' he
  exact congrArg (fun z => (B.packet X).pairing j z) ((B.P X).family.gen_eq (E.reads k k' he))

private theorem Fiber.single {E : Fiber D X} {F : MixedHead.Family B X Y}
    {π π' : TableOcc B} {v : TableIrr B} (h : E.Head F π v) (h' : E.Head F π' v) : π = π' := by
  obtain ⟨j,rfl,rfl⟩ := h
  obtain ⟨k,rfl,hk⟩ := h'
  exact congrArg E.occ (F.distinct (eq_of_heq (Sigma.mk.inj hk).2))

private theorem Fiber.group {E : Fiber D X} {F : MixedHead.Family B X Y}
    {π : TableOcc B} {v : TableIrr B} (h : E.Head F π v) : v.1 = (B.P Y).group := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

private theorem Fiber.classify {E : Fiber D X} {F : MixedHead.Family B X Y}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)} {φ : Multiset (W × ℕ)} {π : TableOcc B} {v : TableIrr B}
    (h : E.Covers F I φ) (hp : TableOcc.param D π = φ) (hv : I (atom (TableOcc.code π)) v ≠ 0) :
    temp v ∨ E.Head F π v := by
  obtain ⟨j,w,rfl,rfl,hw⟩ := h π hp v hv
  by_cases e : w = F.quotient j
  · exact .inr ⟨j,rfl,by rw [e]⟩
  · exact .inl (F.other j w hw e)

end MixedTable
open MixedTable

/-- The inner occurrence map preserves the old generators and the standard
quotients distinguish all labels on the two indicated groups. -/
theorem mixedTable : MixedTableStatement.{t,v,k,i,g,r,o,a,w} := by
  intro V _ _ K B J R W D x y z h L E U F Q I φ b n j one real diff keep added cover₀ cover
  refine ⟨?_,?_,?_,?_⟩
  · rintro π π' v (h₁|h₁) (h₂|h₂)
    · exact Fiber.single h₁ h₂
    · exact (diff ((Fiber.group h₁).symm.trans (Fiber.group h₂))).elim
    · exact (diff ((Fiber.group h₂).symm.trans (Fiber.group h₁))).elim
    · exact Fiber.single h₁ h₂
  · rintro π (hπ|hπ) v hv
    · exact (Fiber.classify cover₀ hπ hv).imp_right Or.inl
    · exact (Fiber.classify cover hπ hv).imp_right Or.inr
  · intro u
    have e := U.gen u (h.places (.inr (j,false)))
    rw [added] at e
    exact e
  intro a
  constructor
  · let _ : Unique {j // B.C.goodType (B.P z).group (h.gl j)} :=
      ⟨⟨j⟩,fun j' => Subtype.ext (Fin.ext (by omega))⟩
    change Finset.univ.val.map (D.label z) = Finset.univ.val.map (D.label h.residual) + _
    rw [← Multiset.map_univ_val_equiv h.places, Multiset.map_map, ← Finset.univ_disjSum_univ,
      Finset.val_disjSum, Multiset.map_disjSum]
    congr 1
    · exact Multiset.map_congr rfl (fun i _ => keep i)
    · refine Eq.trans (Multiset.map_congr rfl (g := fun _ => (b,n)) ?_) ?_
      · rintro ⟨l,s⟩ _
        have : l = j := Subsingleton.elim _ _
        subst l
        exact added s
      · simp
  · intro c d hm
    obtain ⟨l,hl⟩ := (TableOcc.mem_param D).mp hm
    change (B.P h.residual).I at l
    change D.label h.residual l = (c,d) at hl
    have e₀ := E.gen a.1 l
    have e₁ := U.gen (L.matchOcc a) (h.keep l)
    rw [hl] at e₀
    rw [keep,hl] at e₁
    have hr := real.2 a (e l)
    rw [BlockProjection.pad_e] at hr
    exact e₁.trans (hr.trans e₀.symm)

end Langlands.Endoscopy.CoTempered
