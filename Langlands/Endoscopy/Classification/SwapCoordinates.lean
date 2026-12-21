import Langlands.Endoscopy.Classification.SwapField
import Langlands.Endoscopy.Classification.SwapEndoscopy
import Langlands.Endoscopy.CoTempered.FieldExchange

/-! # Ordered endoscopic choices in a common Weil catalog -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o l a t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {V : Type l} [Group V] [TopologicalSpace V] {U : Type t} [Group U] [TopologicalSpace U]

private theorem sized_transport_injective (e : V ≃* U) (hc : Continuous e.symm) :
    Function.Injective (fun q : Σ n, AClass nonarchimedean V n =>
      (⟨q.1, transportAClass e hc q.2⟩ : Σ n, AClass nonarchimedean U n)) := by
  rintro ⟨n,p⟩ ⟨m,q⟩ h
  have hd : n = m := congrArg Sigma.fst h
  subst m
  have he : transportAClass e hc p = transportAClass e hc q := eq_of_heq (Sigma.mk.inj h).2
  congr 1
  revert he
  refine Quotient.inductionOn₂ p q ?_
  intro P Q hPQ
  obtain ⟨A,hA⟩ := Quotient.exact hPQ
  refine Quotient.sound ⟨A,?_⟩
  rintro ⟨⟨w,d⟩,z⟩
  obtain ⟨y,rfl⟩ := e.symm.surjective w
  exact hA ((y,d),z)

namespace PacketTable
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {P : StarPlace.{t,u} W}
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

/-- Identification of a block after exchanging the two special linear factors,
including the equality of dimensions. -/
def SwapPair (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (b d : B.C.Block) : Prop :=
  (⟨_,aClassOf (ρ d)⟩ : Σ n, AClass nonarchimedean V n) =
    ⟨_,swapClass (aClassOf (ρ b))⟩

namespace BlockModels
variable {τ : ∀ b, ARep nonarchimedean U (B.C.dim b)} (M : B.BlockModels ρ)
    (N : B.BlockModels τ) (y : Key K)

theorem swapPair_iff (hc : Continuous (M.changeWeil N y).symm) (b d : B.C.Block) :
    B.SwapPair ρ b d ↔ B.SwapPair τ b d := by
  unfold SwapPair
  rw [← (sized_transport_injective (M.changeWeil N y) hc).eq_iff]
  simp only [transportAClass_swap, M.transport_block N y hc]

theorem weilSum_change (blocks : Multiset B.C.Block) :
    B.weilSum ρ blocks = B.weilSum τ blocks ∘ M.changeWeil N y := by
  funext z
  rw [Function.comp_apply, weilSum, weilSum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro b _
  rw [← M.trace y.G y.field_eq, ← N.trace y.G y.field_eq]
  simp only [changeWeil, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

include M N y in
theorem transport_choices {G : Index (Quadratic W)} (h : D.WeilChoices ρ G) :
    D.WeilChoices τ G := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun k tr => f k (tr ∘ M.changeWeil N y), ?_⟩
  intro z hz s
  simpa only [M.weilSum_change N y] using hf z hz s

end BlockModels

/-- Choices on the input catalog. The quotient map is specified only on
pairs of generators whose blocks are exchanged. -/
structure Transfers.CatalogChoices (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (d : B.Swap x) : Prop where
  choices : D.WeilChoices ρ x.G
  closed : ∀ b, ∃ c, B.SwapPair ρ b c
  generators : ∀ j k, B.SwapPair ρ ((B.P x).block j) ((B.P d.original).block k) →
    d.quotient ((B.P x).family.gen j) = (B.P d.original).family.gen k

/-- Transfer to the field model and obtain a single block permutation on the
whole table. Only the forward map of the input catalog needs continuity. -/
theorem Transfers.CatalogChoices.field {d : B.Swap x} (h : D.CatalogChoices ρ d)
    (exchange : FieldExchangeStatement.{t,u,v,w,i,g,r,o}) (A : PacketCoordinates B)
    (M : B.BlockModels ρ) (N : StarFieldModels P B) (hc : Continuous (M.weil x.G x.field_eq))
    (tw : B.CommonTwist ρ) :
    B.CommonTwist N.rep ∧ D.WeilChoices N.rep x.G ∧
      ∃ σ : Equiv.Perm B.C.Block, (∀ y, ExchangesAt B y σ) ∧ SwapComponent σ d := by
  let e := N.models.weil x.G x.field_eq
  have ht : Continuous (M.changeWeil N.models x).symm :=
    hc.comp (e.toEquiv.toHomeomorphOfIsInducing (field_isInducing N x)).symm.continuous
  have he (b c) : B.SwapPair ρ b c ↔ N.Swapped b c := M.swapPair_iff N.models x ht b c
  obtain ⟨σ,hσ,_,hx,_⟩ := exchange N A fun b => by
    obtain ⟨c,hc'⟩ := h.closed b
    exact ⟨c,(he b c).mp hc'⟩
  refine ⟨M.transport_twists N.models x ht tw, M.transport_choices N.models x h.choices, σ,hx,?_⟩
  intro j k hk
  apply h.generators j k
  rw [hk]
  exact (he _ _).mpr (hσ _)

theorem AubertFamily.OrderedData.of_catalog {d : B.Swap x} {R : B.Models}
    (exchange : FieldExchangeStatement.{t,u,v,w,i,g,r,o}) (A : PacketCoordinates B)
    (M : B.BlockModels ρ) (N : StarFieldModels P B) (hc : Continuous (M.weil x.G x.field_eq))
    (tw : B.CommonTwist ρ) (h : D.CatalogChoices ρ d)
    (cuts : ∀ s, ∃ Y : D.OrderedCuts x s, Y.Inputs R ∧ Y.OriginalRows d) :
    AubertFamily.OrderedData D N R d := by
  obtain ⟨ht,hw,hs⟩ := h.field exchange A M N hc tw
  exact ⟨ht,hw,hs,cuts⟩

end PacketTable
end Langlands.Endoscopy.Classification
