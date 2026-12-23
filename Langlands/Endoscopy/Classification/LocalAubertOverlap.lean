import Langlands.Endoscopy.Classification.LocalPacketRecovery
import Langlands.Endoscopy.Classification.LocalAubertExtension
import Langlands.Endoscopy.Classification.LocalIndependenceProof

/-! # Compatibility of the Aubert and tempered prescriptions -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- A connected test on a twisted factor has a principal preimage in
the coordinates of its chosen key. -/
def Side.PrincipalImage {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (t : B.S.ConnectedTest d.factor.param.group) : Prop :=
  ∃ f, (D.L d.key).matching (D.L d.key).principal f
    ((show d.factor.param.group = (B.P d.key).group from
      congrArg ECR.Parameter.group d.eq.symm) ▸ t)

/-- Tests admitting an ordered match with principal preimages on both sides. -/
def Transfers.OverlapTest (x : Key K) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) : Prop :=
  B.S.Support (B.P x) s f ∧ ∃ t, (D.E x s).Matches f t ∧
    (D.choice x s).pos.PrincipalImage D t.1 ∧ (D.choice x s).neg.PrincipalImage D t.2

/-- The part of tempered input needed at keys of one table. -/
def Transfers.TemperedThrough (n : ℕ) : Prop :=
  ∀ y : Key K, y.G.degree ≤ n → y.G.Tempered y.ψ →
    D.ECR1 y ∧ D.ECR2 y ∧ (B.packet y).MultiplicityFree

theorem AubertRow.packet_free {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow R x) (J : B.Duality)
    (hf : (B.packet X.swap.original).MultiplicityFree) : (X.packet J).MultiplicityFree := by
  have hcast : ∀ {H H' : B.C.G} (e : H = H') (p q : B.S.Irr H),
      (e ▸ p : B.S.Irr H') = e ▸ q → p = q := by
    intro _ _ e p q h
    subst e
    exact h
  intro j k he
  exact hf (hcast _ _ _ (J.injective _ he))

namespace AubertFamily
variable (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

/-- Virtual comparisons at a key in the intersection. The table packet
at that key need not have been identified with the constructed packet. -/
structure ComparisonAt (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : Prop where
  star : (U.source x h c).Star U.J
  virtual : (U.source x h c).Virtual U.J
  principal : ∃ T, U.Principal D x h c T ∧ U.Normalized D x T
  ordered : ∃ cl, U.Endoscopic D x h c cl

/-- The geometric generation and determinant conditions needed for recovery. -/
def OverlapTests : Prop :=
  ∀ (x : Key K) h c, x.G.Tempered x.ψ →
    B.S.SpansSupport (B.P x) (D.OverlapTest x) ∧
    B.S.RecoveryComponents ((U.source x h c).packet U.J) (B.packet x)

private theorem cast_principal {y : Key K} (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ)
    (hc : U.ComparisonAt D y hy.1 hy.2) (ht : D.ECR1 y)
    {Q : ECR.Parameter.{u,v,w,i} B.C} (e : B.P y = Q) (t : B.S.ConnectedTest Q.group)
    (hm : ∃ f, (D.L y).matching (D.L y).principal f
      ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group e.symm) ▸ t)) :
    B.S.connectedValue Q (e ▸ B.packet y) t =
      U.R.beta (B.P y).blocks * (U.source y hy.1 hy.2).sum U.J 0
        ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group e.symm) ▸ t.val) := by
  subst e
  obtain ⟨f, hf⟩ := hm
  obtain ⟨T, hp, hn⟩ := hc.principal
  rw [← ht f t hf, hn f, hp f t hf]

variable (hp : ∀ y, B.Presents y) (ht : D.TemperedThrough n)
    (hc : ∀ (x : Key K) h c, x.G.Tempered x.ψ → U.ComparisonAt D x h c)

include hp ht hc

private theorem side_principal {x : Key K} (hx : x.G.Tempered x.ψ)
    {M : Multiset B.C.Block} (d : B.Side x M) (le : M ≤ (B.P x).blocks)
    (hd : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (t : B.S.ConnectedTest d.factor.param.group) (hm : d.PrincipalImage D t) :
    B.S.connectedValue d.factor.param (d.eq ▸ B.packet d.key) t =
      U.R.beta (B.P d.key).blocks * U.sideSum d hd t := by
  have h := d.tempered_of_le le hp hx
  exact U.cast_principal D hd (hc _ _ _ h) (ht _ hd.1 h).1 d.eq t hm

/-- The two prescriptions agree on any common test, by the tempered
relations on the original table and the virtual transfers alone. -/
theorem distribution_overlap (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (hx : x.G.Tempered x.ψ) (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : D.OverlapTest x s f) :
    B.S.distribution (B.P x) ((U.source x h c).packet U.J) s f =
      B.S.distribution (B.P x) (B.packet x) s f := by
  obtain ⟨hs, hv, -, cl, he⟩ := hc x h c hx
  obtain ⟨supp, t, hm, hm₁, hm₂⟩ := hf
  have split := Generic.split_blocks (P := B.P x) s
  have h₁ := U.side_principal D hp ht hc hx (D.choice x s).pos
    (by rw [← split]; exact le_self_add) (cl s).1 t.1 hm₁
  have h₂ := U.side_principal D hp ht hc hx (D.choice x s).neg
    (by rw [← split]; exact le_add_self) (cl s).2 t.2 hm₂
  let X := U.source x h c
  have hpos : U.R.beta (B.P (D.choice x s).pos.key).blocks = U.R.beta ((B.P x).plus s) := by
    rw [(D.choice x s).pos.eq]
    exact X.beta_factor U.J hs hv _
  have hneg : U.R.beta (B.P (D.choice x s).neg.key).blocks = U.R.beta ((B.P x).minus s) := by
    rw [(D.choice x s).neg.eq]
    exact X.beta_factor U.J hs hv _
  have ha : B.S.distribution (B.P x) (X.packet U.J) s f =
      (X.data U.J hs hv).correction s * U.R.beta (B.P x).blocks * X.sum U.J s f :=
    (X.data U.J hs hv).distribution s f supp
  refine ha.trans ?_
  symm
  rw [← (ht x h hx).2.1 s f supp t hm]
  refine (congrArg₂ (· * ·) h₁ h₂).trans ?_
  rw [hpos, hneg, mul_mul_mul_comm, X.correction_mul U.J hs hv s]
  exact congrArg (_ * ·) (he s f supp t hm).symm

/-- Fixity on the intersection, with the same pairing at every occurrence. -/
theorem overlap_of_tests (tests : U.OverlapTests D) : U.Overlap := by
  intro x h c hx
  let X := U.source x h c
  have hf := X.packet_free U.J (ht X.swap.original h X.swap.tempered).2.2
  obtain ⟨span, actions⟩ := tests x h c hx
  exact B.S.matches_of_spanning (X.packet U.J) (B.packet x) hf (ht x h hx).2.2
    (localIndependence.2 B x) actions span (U.distribution_overlap D hp ht hc x h c hx)

end AubertFamily
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

theorem temperedThrough (t : L.TemperedInput G) (K : Option (Quadratic W)) :
    (L.transfer K).TemperedThrough G.degree := by
  rintro ⟨H, e, ψ⟩ h ht
  subst K
  obtain ⟨⟨-, h₁, h₂⟩, hsub⟩ := t H h ψ ht
  exact ⟨h₁, h₂, ((L.table _).subset_iff _ |>.mp hsub).1⟩

end LocalSystem
end Langlands.Endoscopy.Classification
