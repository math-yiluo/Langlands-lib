import Langlands.Endoscopy.Classification.SwapOrdered
import Langlands.Endoscopy.Classification.SwapSide
import Langlands.Endoscopy.Classification.OrderedAubert
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Classification.LocalAubertProof
import Langlands.Endoscopy.CoTempered.StarField

/-! # Ordered Aubert transfer at a co-tempered key -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet CoTempered Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o a l b
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {P : StarPlace.{b,u} W} {n : ℕ}

namespace BlockModels
variable {V : Type b} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.BlockModels ρ)

include M in
theorem closed (tw : B.CommonTwist ρ) (hp : ∀ z, B.Presents z) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : AubertFamily.Closed (n := n) D x := by
  have ht : B.DeligneTwist := by
    apply B.deligneTwist_of_weilTwists
    apply M.weilTwists
    intro η hη hd b
    obtain ⟨_,hv⟩ := tw η hη hd
    obtain ⟨χ,hχ,_,he⟩ := hv b
    exact ⟨χ,hχ,he⟩
  intro s
  obtain ⟨hdim, _, good⟩ := (localFactors B).2.2 D x s
  obtain ⟨ha,hb⟩ := good hp ht c
  exact ⟨⟨(Nat.le_add_right _ _).trans (hdim.le.trans h), ha⟩,
    ⟨(Nat.le_add_left _ _).trans (hdim.le.trans h), hb⟩⟩

end BlockModels

private theorem field_coordinates (M : StarFieldModels P B) (x : Key K) :
    GroundCompatible M.models ∧ SemisimpleParameters K := by
  constructor
  · intro y z u v
    rw [← P.base.injective.eq_iff, ← M.agrees y, ← M.agrees z, Subtype.val_inj]
  · have hg (G : Index (Quadratic W)) : Topology.IsInducing (ground G) := by
      cases G with
      | unitary _ _ => exact Topology.IsInducing.subtypeVal
      | _ => exact Topology.IsInducing.id
    let e := M.models.weil x.G x.field_eq
    have hi : Topology.IsInducing e := by
      apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
      have hi : Topology.IsInducing (P.base ∘ ground x.G) :=
        P.base.toHomeomorph.isInducing.comp (hg x.G)
      rw [← show Subtype.val ∘ e = P.base ∘ ground x.G from funext (M.agrees x)] at hi
      exact hi
    exact semisimpleParameters_of_key P.F P.E x
      { e with continuous_toFun := hi.continuous
               continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hi).continuous_invFun }

namespace Transfers.OrderedCuts

/-- Comparison of geometric rows at the tempered source. A row need only
be supplied when the component, ordered groups and embeddings' twisting
characters agree. No identification of the parameters is required here. -/
def OriginalRows {s : A (B.P x).I} (Y : D.OrderedCuts x s) (d : B.Swap x) : Prop :=
  ∀ t : A (B.P d.original).I,
    (B.P x).family.det s = (B.P d.original).family.det t →
    (D.choice d.original t).pos.key.G = (D.choice x s).pos.key.G →
    (D.choice d.original t).neg.key.G = (D.choice x s).neg.key.G →
    (D.choice d.original t).pos.factor.eta = (D.choice x s).pos.factor.eta →
    (D.choice d.original t).neg.factor.eta = (D.choice x s).neg.factor.eta →
    ∃ Z : D.OrderedCuts d.original t, Z.Realizes ∧ Y.groupOrbits.Covers Z.groupOrbits

end Transfers.OrderedCuts

namespace AubertFamily
variable {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    {h : x.G.degree ≤ n} {c : x.G.CoTempered x.ψ}

/-- Local inputs on the field catalog and the ordered cuts. There is one
permutation for the entire table, and just one system of cuts at each
representative for the descent and the comparison of regular rows. -/
structure OrderedData (D : B.Transfers.{u,v,w,i,g,r,o,a}) (M : StarFieldModels P B)
    (R : B.Models) (d : B.Swap x) : Prop where
  twists : B.CommonTwist M.rep
  choices : D.WeilChoices M.rep x.G
  exchange : ∃ σ : Equiv.Perm B.C.Block, (∀ y, ExchangesAt B y σ) ∧ SwapComponent σ d
  cuts : ∀ s, ∃ Y : D.OrderedCuts x s, Y.Inputs R ∧ Y.OriginalRows d

private theorem orderedKeys (M : StarFieldModels P B) (A : PacketCoordinates B)
    (catalog : StarCatalogStatement.{u,v,w,i,g,r,o,b}) (labels : SwapLabelsStatement.{u,v,w,i,g,r,o})
    (hp : ∀ z, B.Presents z) (R : B.Models) (H : OrderedData D M R (U.source x h c).swap)
    (cl : Closed (n := n) D x) (s : Packet.A (B.P x).I) :
    ∃ m : U.Alignment D x h c cl s, U.EndoscopicKeys D x h c cl s m := by
  obtain ⟨hg,ss⟩ := field_coordinates M x
  obtain ⟨σ,ex,hσ⟩ := H.exchange
  obtain ⟨F,_,hf⟩ := M.models.exists_interchange catalog labels A hg H.twists hp σ ex
  obtain ⟨J,hJ⟩ := hf x (U.source x h c).swap hσ
  have hs := M.models.sideChoices hg hp H.choices J hJ s
  obtain ⟨Y,hy,ho⟩ := H.cuts s
  obtain ⟨Z,hz,he⟩ := ho (J.representative s) (J.det_rep s) hs.pos hs.neg hs.posTwist hs.negTwist
  let m : U.Alignment D x h c cl s := alignment cl J ss hp hJ hs
  exact ⟨m, endoscopicKeys_of_rows m J rfl Y Z hy.2.2.2.2.1 hz he⟩

/-- For an assigned family with the sign and virtual character formulas,
the packet relation and the virtual comparison are equivalent. This uses
neither principal transfer nor a multiplicity assumption. -/
theorem endoscopic_iff_ecr2 (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ) (cl : Closed (n := n) D x) :
    U.Endoscopic D x h c cl ↔ D.ECR2 x := by
  unfold Endoscopic Transfers.ECR2 ECR.ECR2Statement
  refine forall_congr' fun s => forall_congr' fun f => forall_congr' fun hf =>
    forall_congr' fun t => forall_congr' fun _ => ?_
  let X := U.source x h c
  have hp : U.R.beta (B.P (D.choice x s).pos.key).blocks = U.R.beta ((B.P x).plus s) := by
    rw [(D.choice x s).pos.eq]
    exact X.beta_factor U.J (hs x h c) (hv x h c) _
  have hn : U.R.beta (B.P (D.choice x s).neg.key).blocks = U.R.beta ((B.P x).minus s) := by
    rw [(D.choice x s).neg.eq]
    exact X.beta_factor U.J (hs x h c) (hv x h c) _
  have hval := congrArg₂ (· * ·)
    (U.side_connectedValue ha hs hv (D.choice x s).pos (cl s).1 t.1)
    (U.side_connectedValue ha hs hv (D.choice x s).neg (cl s).2 t.2)
  change (D.E x s).value t = _ at hval
  have hne : U.R.beta ((B.P x).plus s) * U.R.beta ((B.P x).minus s) ≠ 0 := by
    unfold InfinitesimalData.beta
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  rw [hval, hp, hn, X.distribution_eq U.J (ha x h c) (hs x h c) (hv x h c) s f hf,
    X.correction_mul U.J (hs x h c) (hv x h c) s, mul_mul_mul_comm, mul_right_inj' hne]
  exact eq_comm

section System
variable {L : LocalSystem.{u,v,w,i,g,r,o,a} W}

/-- Apply ordered descent to the virtual packets, using the original
character identity only on the tempered source. -/
theorem endoscopic_of_ordered (ordered : OrderedAubertStatement.{u,v,w,i,g,r,o,a,l})
    (catalog : StarCatalogStatement.{u,v,w,i,g,r,o,b}) (labels : SwapLabelsStatement.{u,v,w,i,g,r,o})
    (M : StarFieldModels P (L.table K)) (A : PacketCoordinates (L.table K))
    (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ) (R : (L.table K).Models) (hj : U.J = (L.table K).duality R)
    (H : OrderedData (L.transfer K) M R (U.source x h c).swap)
    (ht : (L.transfer K).ECR2 (U.source x h c).swap.original) :
    ∃ cl : Closed (n := n) (L.transfer K) x, U.Endoscopic (L.transfer K) x h c cl := by
  have cl := M.models.closed H.twists (L.presents K) (L.transfer K) h c
  have ha := ordered L K n U x h c R hj fun s => by
    obtain ⟨Y,hy,_⟩ := H.cuts s
    exact ⟨Y,hy⟩
  exact ⟨cl,U.endoscopic_of_aubert _ x h c cl ha
    (orderedKeys M A catalog labels (L.presents K) R H cl) ht (L.presents K)⟩

/-- The ordered character relation with the original packet furnished by
the tempered input at the same ambient degree. -/
theorem ecr2_of_ordered (ordered : OrderedAubertStatement.{u,v,w,i,g,r,o,a,l})
    (catalog : StarCatalogStatement.{u,v,w,i,g,r,o,b}) (labels : SwapLabelsStatement.{u,v,w,i,g,r,o})
    {G : Index (Quadratic W)} (ψ : G.Param) (c : G.CoTempered ψ)
    (M : StarFieldModels P (L.table G.extension)) (A : PacketCoordinates (L.table G.extension))
    (U : (L.table G.extension).AubertFamily.{u,v,w,i,g,r,o,l} G.degree)
    (R : (L.table G.extension).Models) (hj : U.J = (L.table G.extension).duality R)
    (H : OrderedData (L.transfer G.extension) M R (U.source (G.key ψ) le_rfl c).swap)
    (ht : L.TemperedInput G) (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual) :
    (L.transfer G.extension).ECR2 (G.key ψ) := by
  let d := (U.source (G.key ψ) le_rfl c).swap
  have hold : (L.transfer G.extension).ECR2 d.original := (ht G le_rfl d.φ d.tempered).1.2.2
  obtain ⟨cl,he⟩ := endoscopic_of_ordered ordered catalog labels M A U le_rfl c R hj H hold
  exact (U.endoscopic_iff_ecr2 ha hs hv le_rfl c cl).mp he

end System
end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
