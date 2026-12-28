import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Joining two nested parabolic presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private theorem trans_family {Q : Type*} {G H J : Index Q}
    (h : G.SameFamily H) (k : H.SameFamily J) : G.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem append_mset {α : Type*} {m n : ℕ} (f : Fin m → α) (k : Fin n → α) :
    Finset.univ.val.map (Fin.append f k) = Finset.univ.val.map f + Finset.univ.val.map k := by
  simp only [Fin.univ_val_map,List.ofFn_add,Fin.append_left',Fin.append_right,Multiset.coe_add]

variable (q : B.Presentation x) (n : B.Presentation q.residual)

/-- Good type needs to agree only on the inner list. -/
def Aligned : Prop :=
  ∀ j, B.C.goodType (B.P q.residual).group (n.gl j) ↔ B.C.goodType (B.P x).group (n.gl j)

abbrev NewPositions (p : B.Presentation x) :=
  {j // B.C.goodType (B.P x).group (p.gl j)}

abbrev JoinedPositions :=
  {j // B.C.goodType (B.P x).group (Fin.append n.gl q.gl j)}

variable {q n} (h : q.Aligned n)

def joinPositions (h : q.Aligned n) : n.NewPositions ⊕ q.NewPositions ≃ q.JoinedPositions n :=
  let P : Fin n.t ⊕ Fin q.t → Prop := Sum.elim
    (fun j => B.C.goodType (B.P q.residual).group (n.gl j))
    (fun j => B.C.goodType (B.P x).group (q.gl j))
  (Equiv.subtypeSum (p := P)).symm.trans (Equiv.subtypeEquiv finSumFinEquiv (by
    intro a
    cases a with
    | inl j => rw [finSumFinEquiv_apply_left,Fin.append_left]; exact h j
    | inr j => simp [P,Fin.append_right]))

def joinPlaces (h : q.Aligned n) :
    (B.P n.residual).I ⊕ (q.JoinedPositions n × Bool) ≃ (B.P x).I :=
  let slots := ((joinPositions h).symm.prodCongr (Equiv.refl Bool)).trans
    (Equiv.sumProdDistrib _ _ _)
  (Equiv.sumCongr (Equiv.refl _) slots).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr n.places (Equiv.refl _)).trans q.places))

theorem joinPlaces_inner (j : n.NewPositions) (b : Bool) :
    joinPlaces h (.inr (joinPositions h (.inl j),b)) =
      q.keep (n.places (.inr (j,b))) := by
  simp only [joinPlaces,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
  rfl

theorem joinPlaces_outer (j : q.NewPositions) (b : Bool) :
    joinPlaces h (.inr (joinPositions h (.inr j),b)) = q.places (.inr (j,b)) := by
  simp only [joinPlaces,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
  rfl

private theorem joined_boundary (he : n.residual.G = Index.splitEven 0) (pos : 0 < n.t + q.t) :
    B.C.dim (Fin.append n.gl q.gl ⟨0,pos⟩) ≠ 1 := by
  by_cases hn : 0 < n.t
  · rw [show (⟨0,pos⟩ : Fin (n.t + q.t)) = Fin.castAdd q.t ⟨0,hn⟩ from Fin.ext rfl,
      Fin.append_left]
    exact n.boundary he hn
  have hz : n.t = 0 := by omega
  have hq : 0 < q.t := by omega
  rw [show (⟨0,pos⟩ : Fin (n.t + q.t)) = Fin.natAdd n.t ⟨0,hq⟩ from Fin.ext (by simp [hz]),
    Fin.append_right]
  rw [n.empty hz] at he
  exact q.boundary he hq

/-- Put blocks adjacent to the residual group first. The old and new places
are transported by the two given equivalences. -/
def joined (h : q.Aligned n) : B.Presentation x where
  residual := n.residual
  same := trans_family q.same n.same
  t := n.t + q.t
  gl := Fin.append n.gl q.gl
  selfDual j := by
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
    cases a with
    | inl k => rw [finSumFinEquiv_apply_left,Fin.append_left,n.selfDual]
    | inr k => rw [finSumFinEquiv_apply_right,Fin.append_right,q.selfDual]
  balance := by
    rw [q.balance,n.balance,Fin.sum_ofFn,Fin.sum_ofFn,Fin.sum_ofFn,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    omega
  boundary := joined_boundary
  empty he := (n.empty (by omega)).trans (q.empty (by omega))
  blocks := by
    have self : B.C.dualConj ∘ Fin.append n.gl q.gl = Fin.append n.gl q.gl := by
      funext j
      obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
      cases a <;> simp [Fin.append_left,Fin.append_right,n.selfDual,q.selfDual]
    rw [q.blocks,n.blocks,self,append_mset,
      show B.C.dualConj ∘ n.gl = n.gl from funext n.selfDual,
      show B.C.dualConj ∘ q.gl = q.gl from funext q.selfDual]
    ac_rfl
  places := joinPlaces h
  keeps k := (q.keeps (n.keep k)).trans (n.keeps k)
  inserts j b := by
    obtain ⟨a,rfl⟩ := (joinPositions h).surjective j
    cases a with
    | inl k =>
      rw [joinPlaces_inner]
      exact ((q.keeps _).trans (n.inserts k b)).trans (Fin.append_left n.gl q.gl k.val).symm
    | inr k =>
      rw [joinPlaces_outer]
      exact (q.inserts k b).trans (Fin.append_right n.gl q.gl k.val).symm

theorem joined_keep (k : (B.P n.residual).I) :
    (joined h).keep k = q.keep (n.keep k) := rfl

theorem joined_inner (j : n.NewPositions) (b : Bool) :
    (joined h).places (.inr (joinPositions h (.inl j),b)) =
      q.keep (n.places (.inr (j,b))) := joinPlaces_inner h j b

theorem joined_outer (j : q.NewPositions) (b : Bool) :
    (joined h).places (.inr (joinPositions h (.inr j),b)) =
      q.places (.inr (j,b)) := joinPlaces_outer h j b

end Langlands.Endoscopy.Classification.PacketTable.Presentation
