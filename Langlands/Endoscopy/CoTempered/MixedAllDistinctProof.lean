import Langlands.Endoscopy.CoTempered.MixedAllDistinct
import Langlands.Endoscopy.Classification.TerminalLists

/-! # Recognition and reuse of aligned principal charts -/

set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllDistinct
open Langlands.Endoscopy.Classification PacketTable
open scoped Classical
universe u g r i o w t v k a l uc ul m z d

set_option maxHeartbeats 5600000 in
/-- Recover the ordered pair from the source kind and twisted blocks, then
reuse either marked positive chart wherever that source occurs. -/
theorem allDistinct : AllDistinctStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,m,z,d} := by
  intro V _ _ K L G Λ S W _ ok c C dual hρ hg I P T F _ _ ρ M A
  let B := L.table K
  let D := L.transfer K
  have ss := semisimpleParameters_of_key c.X.D.factors.F c.X.D.factors.E c.key c.T.field.move
  -- The marked pairs satisfy these equations even though `Used` excludes their labels.
  let Linked (x y : Key K) : Prop :=
    x.G = y.G ∧ (B.P x).blocks = (B.P y).blocks.map I.flip
  have pos (s) : Linked (D.choice P.y s).pos.key (D.choice P.x (T.move s)).pos.key :=
    ⟨(A.pos s).group, (A.pos s).blocks⟩
  have linked {x y} (h : Used T x y) : Linked x y := by
    obtain ⟨_, s, _, _, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · exact pos s
    · exact ⟨(A.neg s).group, (A.neg s).blocks⟩
  have unique {x y x' y'} (p : Linked x y) (q : Linked x' y') (h : Same B x x') :
      x = x' ∧ y = y' := by
    have idx : x.G = x'.G :=
      M.toBlockModels.group_eq M.compatible (L.presents K) h.1 (by rw [h.2])
    have blocks : (B.P y).blocks = (B.P y').blocks :=
      Multiset.map_injective I.flip.injective (p.2.symm.trans (h.2.trans q.2))
    exact ⟨key_eq_of_blocks ss (L.presents K) idx h.2,
      key_eq_of_blocks ss (L.presents K) (p.1.symm.trans (idx.trans q.1)) blocks⟩
  refine ⟨fun _ _ _ _ p q h => unique (linked p) (linked q) h, ?_⟩
  intro hK R J n A₀ Y D' s₁ a₀ b₀ a₁ b₁ lift degrees hY shape t₀ t₁ whole plus rest x y h
  obtain ⟨d₀, d₁⟩ := degrees (J := L.transfer K) P A.facts.minus Y hY
  have parity (j) : R.Parity (Y.X j) Y.ε := by
    unfold MixedOperators.RowContext.Parity
    rw [lift]
    exact Y.parity j
  by_cases h₀ : Same B x a₀
  · obtain ⟨rfl, rfl⟩ := unique (linked h) (pos 0) h₀
    refine ⟨t₀, _, Y.d, Y.X, ?_, hY.2.1, ⟨Y.ε, parity⟩,
      .inr ⟨Y.k.castSucc, Y.temp, shape⟩, whole⟩
    rw [map_zero]
    exact d₀
  by_cases h₁ : Same B x a₁
  · obtain ⟨rfl, rfl⟩ := unique (linked h) (pos s₁) h₁
    refine ⟨t₁, Y.m, fun j => Y.d j.castSucc, fun j => Y.X j.castSucc, ?_,
      fun j => hY.2.1 _, ⟨Y.ε, fun j => parity _⟩,
      .inr ⟨Y.k, fun j hj => Y.temp _ (fun e => hj (Fin.castSucc_injective _ e)), shape⟩, plus⟩
    dsimp only [s₁]
    rw [AddEquiv.apply_symm_apply]
    exact d₁
  exact rest x y ⟨h, h₀, h₁⟩

end Langlands.Endoscopy.CoTempered.MixedAllDistinct
