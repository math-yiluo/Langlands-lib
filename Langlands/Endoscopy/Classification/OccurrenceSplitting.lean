import Langlands.Endoscopy.Classification.ComponentInductionProof
import Langlands.Endoscopy.Classification.KernelDescent

/-! # Occurrence splittings from the lower intertwining relation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- The summands are indexed over each residual occurrence. The scalar formula
is asserted only for these inclusions. -/
structure OccurrenceSplitting (R : D.Operators) (p : B.Presentation x) where
  slot : (B.packet p.residual).Occ → Type o
  [finite : ∀ j, Fintype (slot j)]
  index : (Σ j, slot j) ≃ (B.packet x).Occ
  split : ∀ j, Summands (R.ind p ((B.packet p.residual).toSupport j))
    (fun b : slot j => ((B.group x).model ((B.packet x).label (index ⟨j,b⟩))).representation)
  eigen : ∀ (z : p.Word) j b v,
    R.selfMap p z ((B.packet p.residual).toSupport j) ((split j).inc b v) =
      B.sign x (index ⟨j,b⟩) (p.component z) • (split j).inc b v
  restricts : ∀ (j) (b : slot j) s, B.sign x (index ⟨j,b⟩) (BlockProjection.pad p.keep s) =
    B.sign p.residual j s

attribute [instance] OccurrenceSplitting.finite

theorem ALIR.descent (h : R.ALIR x) (laws : R.ActionLaws p) : R.Descent p := by
  apply laws.descent
  intro U hU _ z w hn hw
  have eq : p.componentHom (p.word z) = p.componentHom (p.word w) := by
    rw [hn,hw,map_one]
  rw [p.componentHom_word,p.componentHom_word] at eq
  have e : (B.P x).family.centralRelations.mkQ (p.component z) =
      (B.P x).family.centralRelations.mkQ (p.component w) := congrArg Multiplicative.toAdd eq
  rw [← (h.2 p z _).1,← (h.2 p w _).1]
  simp only [ECR.Spectrum.distribution,map_add,e]

private theorem matched_splitting {M : R.ActionAt p} (hm : R.Models p M) (d : M.Marking)
    (j : (B.packet p.residual).Occ) (lab : M.summand ((B.packet p.residual).label j) →
      B.S.Irr (B.P x).group)
    (he : ∀ b, lab b = M.label ((B.packet p.residual).label j) b)
    (χ : M.summand ((B.packet p.residual).label j) → A (B.P x).I → ℂ)
    (hc : ∀ b s, χ b s = d.character ⟨j,b⟩ ((B.P x).family.centralRelations.mkQ s)) :
    ∃ S : Summands (R.ind p ((B.packet p.residual).toSupport j))
        (fun b => ((B.group x).model (lab b)).representation),
      ∀ (z : p.Word) b v, R.selfMap p z ((B.packet p.residual).toSupport j) (S.inc b v) =
        χ b (p.component z) • S.inc b v := by
  have eq := funext he
  subst lab
  have ec : χ = fun b s => d.character ⟨j,b⟩ ((B.P x).family.centralRelations.mkQ s) :=
    funext fun b => funext (hc b)
  subst χ
  refine ⟨d.split j,?_⟩
  intro z b v
  rw [← hm j z]
  exact d.eigen j b _ v

theorem ALIR.occurrenceSplitting (h : R.ALIR x) (laws : R.ActionLaws p) :
    Nonempty (R.OccurrenceSplitting p) := by
  obtain ⟨N,⟨split⟩,_⟩ := h.1 p
  let L : R.Lists p := ⟨N.Summand,N.label,split⟩
  obtain ⟨M,hm⟩ := (h.descent laws).models L
  obtain ⟨d⟩ := M.marking
  obtain ⟨e,hl,hχ⟩ := ((componentInduction M).2 d).2.2 (B.packet x) |>.mp
    (hm.compare fun z f => (h.2 p z f).1)
  choose S hs using fun j => matched_splitting hm d j
    (fun b => (B.packet x).label (e ⟨j,b⟩)) (fun b => hl ⟨j,b⟩)
    (fun b => B.sign x (e ⟨j,b⟩)) (fun b s => hχ ⟨j,b⟩ ((B.P x).family.centralRelations.mkQ s))
  refine ⟨⟨fun j => M.summand ((B.packet p.residual).label j), e, S, fun z j => hs j z, ?_⟩⟩
  intro j b s
  exact (hχ ⟨j,b⟩ _).trans (d.restricts ⟨j,b⟩ s)

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
