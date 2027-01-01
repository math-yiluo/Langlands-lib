import Langlands.Endoscopy.Classification.ComponentCoStage
import Langlands.Endoscopy.Classification.LocalReferenceProducts

/-! # Recovering the common packet at a key and its selected factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a l b d e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {x : Key K}

/-- Only the principal calculation is used one level below a key in the overlap. -/
def NormalizedPrincipal (y : Key K) : Prop :=
  ∀ h c, ∃ T, U.Principal D y h c T ∧ U.Normalized D y T

/-- Additional inputs when the key is also tempered. The action is on
the existing tempered packet alone. -/
structure FactorComparisons (x : Key K) : Prop where
  action : B.C.kind (B.P x).group = .evenO →
    ∃ t : B.S.DetTwist (B.P x).group, Nonempty (B.Action x t)
  principal : ∀ s, U.NormalizedPrincipal D (D.choice x s).pos.key ∧
    U.NormalizedPrincipal D (D.choice x s).neg.key

/-- Inputs for agreement at a tempered factor selected by the ambient key. -/
structure OverlapData (y : Key K) (h : y.G.degree ≤ n) (c : y.G.CoTempered y.ψ) : Prop where
  factors : U.FactorComparisons D y
  charts : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,d,e} D y s, C.ProductTests
  ordered : ∃ cl, U.Endoscopic D y h c cl

private theorem principal_cast {y : Key K} (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ)
    (p : U.NormalizedPrincipal D y) (ht : D.ECR1 y)
    {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P y = Q) (t : B.S.ConnectedTest Q.group)
    (hm : ∃ f, (D.L y).matching (D.L y).principal f
      ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group eq.symm) ▸ t)) :
    B.S.connectedValue Q (eq ▸ B.packet y) t =
      U.R.beta (B.P y).blocks * (U.source y hy.1 hy.2).sum U.J 0
        ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group eq.symm) ▸ t.val) := by
  subst eq
  obtain ⟨f,hf⟩ := hm
  obtain ⟨T,pr,norm⟩ := p hy.1 hy.2
  rw [← ht f t hf, norm f, pr f t hf]

variable (hp : ∀ y, B.Presents y) (ht : D.TemperedThrough n)
include hp ht

private theorem factor_value (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (hx : x.G.Tempered x.ψ) (hs : (U.source x h c).Star U.J)
    (hv : (U.source x h c).Virtual U.J)
    {M : Multiset B.C.Block} (q : B.Side x M) (le : M ≤ (B.P x).blocks)
    (hq : q.key.G.degree ≤ n ∧ q.key.G.CoTempered q.key.ψ)
    (p : U.NormalizedPrincipal D q.key)
    (t : B.S.ConnectedTest q.factor.param.group) (hm : q.PrincipalImage D t) :
    B.S.connectedValue q.factor.param (q.eq ▸ B.packet q.key) t =
      U.R.beta M * U.sideSum q hq t := by
  have temp := q.tempered_of_le le hp hx
  have beta : U.R.beta (B.P q.key).blocks = U.R.beta M := by
    rw [q.eq]
    exact (U.source x h c).beta_factor U.J hs hv _
  rw [← beta]
  exact U.principal_cast D hq p (ht _ hq.1 temp).1 q.eq t hm

/-- Use the existing tempered character relations on the overlap. The
constructed packet only enters by its virtual distribution formula. -/
theorem assigned_of_products (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (hx : x.G.Tempered x.ψ) (hs : (U.source x h c).Star U.J)
    (hv : (U.source x h c).Virtual U.J) (F : U.FactorComparisons D x)
    (refs : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,d,e} D x s, C.ProductTests)
    {cl : Closed (n := n) D x} (ord : U.Endoscopic D x h c cl) :
    (U.source x h c).Assigned U.J := by
  let X := U.source x h c
  have free := X.packet_free U.J (ht X.swap.original h X.swap.tempered).2.2
  have span : B.S.SpansSupport (B.P x) (D.OverlapTest x) := by
    apply Transfers.spansSupport_of_image.{u,v,w,i,g,r,o,a,b,d,e}
    intro s
    obtain ⟨C,p⟩ := refs s
    exact ⟨C,C.generated_of_productTests p⟩
  refine B.S.matches_of_reference (X.packet U.J) (B.packet x) free (ht x h hx).2.2
    (localIndependence.2 B x) (fun e => ⟨B.splitComponentTests x, F.action e⟩) span ?_
  rintro s f ⟨supp,t,hm,mp,mn⟩
  have split := Generic.split_blocks (P := B.P x) s
  have pos := U.factor_value D hp ht h c hx hs hv (D.choice x s).pos
    (by rw [← split]; exact le_self_add) (cl s).1 (F.principal s).1 t.1 mp
  have neg := U.factor_value D hp ht h c hx hs hv (D.choice x s).neg
    (by rw [← split]; exact le_add_self) (cl s).2 (F.principal s).2 t.2 mn
  refine ((X.data U.J hs hv).distribution s f supp).trans ?_
  symm
  rw [← (ht x h hx).2.1 s f supp t hm]
  refine (congrArg₂ (· * ·) pos neg).trans ?_
  rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (X.correction_mul U.J hs hv s).symm (ord s f supp t hm).symm

variable (out : U.AssignedOutside) (hs : U.Star) (hv : U.Virtual)
include out hs hv

private theorem selected_assignment {y : Key K}
    (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ)
    (data : y.G.Tempered y.ψ → U.OverlapData.{u,v,w,i,g,r,o,a,l,b,d,e} D y hy.1 hy.2) :
    (U.source y hy.1 hy.2).Assigned U.J := by
  by_cases temp : y.G.Tempered y.ψ
  · obtain ⟨fac,charts,cl,ord⟩ := data temp
    exact U.assigned_of_products D hp ht _ _ temp (hs _ _ _) (hv _ _ _) fac charts ord
  · exact out y _ _ temp

/-- Character relations and the prescription using agreement only at
the ambient key and the two factors chosen at each component. -/
theorem at_selected (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {T : Twisted D x} (pr : U.Principal D x h c T) (norm : U.Normalized D x T)
    {cl : Closed (n := n) D x} (ord : U.Endoscopic D x h c cl)
    (refs : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,d,e} D x s, C.ProductTests)
    (top : x.G.Tempered x.ψ → U.FactorComparisons D x)
    (sides : ∀ s,
      let q := D.choice x s
      (q.pos.key.G.Tempered q.pos.key.ψ →
        U.OverlapData.{u,v,w,i,g,r,o,a,l,b,d,e} D q.pos.key (cl s).1.1 (cl s).1.2) ∧
      (q.neg.key.G.Tempered q.neg.key.ψ →
        U.OverlapData.{u,v,w,i,g,r,o,a,l,b,d,e} D q.neg.key (cl s).2.1 (cl s).2.2)) :
    (U.source x h c).Prescribed U.J ∧ (B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x) ∧
      (B.packet x).MultiplicityFree := by
  let X := U.source x h c
  have ax := U.selected_assignment D hp ht out hs hv (y := x) ⟨h,c⟩
    (fun temp => ⟨top temp,refs,cl,ord⟩)
  have free := (ht X.swap.original h X.swap.tempered).2.2
  refine ⟨X.prescribed_of_assignment U.J ax (hs _ _ _) (hv _ _ _),
    U.character_at D h c (hp x) ax (hs _ _ _) (hv _ _ _) pr norm ord ?_,
    X.free_of_assignment U.J ax free⟩
  intro s
  have ap := U.selected_assignment D hp ht out hs hv (cl s).1 (sides s).1
  have an := U.selected_assignment D hp ht out hs hv (cl s).2 (sides s).2
  exact ⟨U.sideIdentity _ _ h c (hs _ _ _) (hv _ _ _) ap (hs _ _ _) (hv _ _ _),
    U.sideIdentity _ _ h c (hs _ _ _) (hv _ _ _) an (hs _ _ _) (hv _ _ _)⟩

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
