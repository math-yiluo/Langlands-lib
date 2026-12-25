import Langlands.Endoscopy.CoTempered.InitialMovement
import Langlands.Endoscopy.CoTempered.InitialRationalExchangeProof
import Langlands.Endoscopy.CoTempered.InitialComponentExchangeProof

/-! # From exact column classes to a nonfixed label -/

noncomputable section
set_option maxHeartbeats 1400000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup Aubert.General Aubert.Twisted
open scoped Classical CategoryTheory.MonObj

universe u j g r t v k i o w a z
namespace InitialColumn

private theorem split {W : Type w} {U : Type a} (S : DerivativeSystem.{w,z} W)
    (e : S.Rep ↪ U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)) (h : InitialSupported S e b F I)
    (t : S.Rep) (ht : InitialDiscrete S t) (hb : ∀ d, (b,d) ∉ S.param t)
    (hne : I (single (e t) 1) ≠ 0) :
    ∃ x y, x ≠ y ∧ I (single (e t) 1) = single x 1 + single y 1 := by
  have hpos : ∃ p, I (single (e t) 1) p ≠ 0 := by
    by_contra! hn
    exact hne (Finsupp.ext hn)
  obtain ⟨p,hp⟩ := hpos
  obtain ⟨σ,rfl,_,_⟩ := h.pair.restrict t p hp
  obtain ⟨x,y,eq,_,_,_⟩ := (h.isolated t ht hb σ (single_le_iff.mpr (Nat.pos_of_ne_zero hp))).1
  refine ⟨e x,e y,?_,eq⟩
  intro he
  have hi := h.pair.simple t (e y)
  rw [eq,he,Finsupp.add_apply,single_eq_same] at hi
  omega

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
section
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {H : B.C.G} {x : TableIrr B →₀ ℕ}

private theorem at_group (hs : ∀ q, x q ≠ 0 → q.1 = H)
    (pair : ∃ p q, p ≠ q ∧ x = single p 1 + single q 1) :
    ∃ π τ : B.S.Irr H, π ≠ τ ∧ x = single ⟨H,π⟩ 1 + single ⟨H,τ⟩ 1 := by
  obtain ⟨⟨G,π⟩,⟨G',τ⟩,hne,rfl⟩ := pair
  have hG : G = H := hs ⟨G,π⟩ (by simp)
  have hG' : G' = H := hs ⟨G',τ⟩ (by simp)
  subst G G'
  exact ⟨π,τ,fun e => hne (by rw [e]),rfl⟩

private theorem other (π τ : B.S.Irr H) (hne : π ≠ τ)
    (hx : x = single ⟨H,π⟩ 1 + single ⟨H,τ⟩ 1) (ρ : B.S.Irr H) (hρ : x ⟨H,ρ⟩ ≠ 0) :
    ∃ σ : B.S.Irr H, ρ ≠ σ ∧ x = single ⟨H,ρ⟩ 1 + single ⟨H,σ⟩ 1 := by
  by_cases e : ρ = π
  · exact ⟨τ,e.symm ▸ hne,by rw [e,hx]⟩
  have e' : ρ = τ := by
    by_contra ne
    have ep : (⟨H,ρ⟩ : TableIrr B) ≠ ⟨H,π⟩ := fun h => e (eq_of_heq (Sigma.mk.inj h).2)
    have et : (⟨H,ρ⟩ : TableIrr B) ≠ ⟨H,τ⟩ := fun h => ne (eq_of_heq (Sigma.mk.inj h).2)
    exact hρ (by rw [hx,Finsupp.add_apply,single_eq_of_ne ep,single_eq_of_ne et,add_zero])
  exact ⟨π,e,by rw [e',hx,add_comm]⟩

private theorem class_pair {A : Type a} [AddCommMonoid A] (cls : B.S.Irr H → A)
    {π τ : B.S.Irr H} (hx : x = single ⟨H,π⟩ 1 + single ⟨H,τ⟩ 1) :
    classes H cls x = cls π + cls τ := by
  rw [hx,map_add,classes,linearCombination_single,linearCombination_single]
  simp

end

private theorem signed {L : LocalGroup.{g}} {D : IndexTwo L.identity.toSubgroup}
    {J : Type j} {M : L.AubertModels.{g,max j g r}} {π τ : L.Irr.{g,max j g r}}
    {x : FiniteLengthGrothendieckGroup.{0,g,max j g r} ℂ L.X}
    (s : Signed.{j,g,r} J L D M π x) (he : x = packetClass L π + packetClass L τ) :
    M.dual π = τ := by
  obtain @⟨lc,na,fin,ord,C,l₀,l₁,h₀,h₁,inj,terminal⟩ := s
  exact initialComponentExchange.{j,g,r}.1 C M π τ ⟨l₀,l₁,h₀,h₁.trans he,inj,terminal⟩

private theorem connected {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : LocalGroup.RationalChart F} {L : LocalGroup.{g}}
    {e : D.X ≃ₜ* L.X} (hc : ∀ x, x ∈ L.identity) (π τ : L.Irr.{g,max (u+1) r})
    {x : FiniteLengthGrothendieckGroup.{0,u,max (u+1) r} ℂ D.X}
    (s : Cuspidal.{u,g,r} D e x) (he : x = D.pointClass e π + D.pointClass e τ) :
    (D.atGroup e hc).dual π = τ := by
  obtain ⟨J,hm,σ,hi,hs,eq⟩ := s
  exact (initialRationalExchange.{u,g,r} D e hc π τ J hm σ hi hs (eq.trans he)).1

end InitialColumn

open InitialColumn

theorem initialMovement : InitialMovementStatement.{u,j,g,r,t,v,k,i,o,w} := by
  intro V _ _ K F _ _ _ _ B W _ J O T U b I act h realize t ht hb hn
  obtain ⟨H,supp,rat,full⟩ := realize t ht hb hn
  obtain ⟨π,τ,hne,hx⟩ := at_group supp
    (InitialColumn.split T.system T.spectrum.code b (T.jac b 1) I h t ht hb hn)
  have moved (ρ : B.S.Irr H) (hρ : (O.models H).dual ρ ≠ ρ) :
      U.symm ⟨H,ρ⟩ ≠ ⟨H,ρ⟩ := by
    rw [act]
    exact fun he => hρ (eq_of_heq (Sigma.mk.inj he).2)
  by_cases even : B.C.kind H = .evenO
  · obtain ⟨D,ρ,hρ,hs⟩ := full even
    refine ⟨⟨H,ρ⟩,hρ,moved ρ ?_⟩
    rw [PacketTable.Operators.models, dite_eq_left even]
    rcases hs with hs | ⟨σ,p⟩
    · obtain ⟨s⟩ := hs
      obtain ⟨σ,hne',he⟩ := other π τ hne hx ρ hρ
      rw [signed.{j,g,max (u+1) r} (τ := σ) s (class_pair (packetClass (B.Y.group H)) he)]
      exact hne'.symm
    · exact initialComponentExchange.{j,g,max (u+1) j g r}.2 D (O.full H even) ρ σ p
  · refine ⟨⟨H,π⟩,?_,moved π ?_⟩
    · change I (single t.code 1) ⟨H,π⟩ ≠ 0
      rw [hx]
      simp
    rw [PacketTable.Operators.models, dite_eq_right even,
      connected.{u,g,max j g r} (B.Y.connected H even) π τ (rat even)
        (class_pair ((O.chart H even).pointClass (O.equiv H even)) hx)]
    exact hne.symm

end Langlands.Endoscopy.CoTempered
