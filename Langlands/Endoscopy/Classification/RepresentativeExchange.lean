import Langlands.Endoscopy.Classification.MarkedMatrix

/-! # Exchanging ordered tests between representatives of one component -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet SimultaneousTransfer CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

namespace Side
variable {m n : Multiset B.C.Block} (P : B.Side x m) (Q : B.Side x n)

/-- Compare two factor tests by principal preimages with the same extended trace. -/
def PrincipalLink (h : B.S.ConnectedTest P.factor.param.group)
    (k : B.S.ConnectedTest Q.factor.param.group) : Prop :=
  ∃ b c, (D.L P.key).matching (D.L P.key).principal b (P.atKey rfl h) ∧
    (D.L Q.key).matching (D.L Q.key).principal c (Q.atKey rfl k) ∧
    (D.L P.key).extendedTheta b = (D.L Q.key).extendedTheta c

variable {D P Q} {h : B.S.ConnectedTest P.factor.param.group}
    {k : B.S.ConnectedTest Q.factor.param.group}

theorem PrincipalLink.value (link : P.PrincipalLink D Q h k) (hp : D.ECR1 P.key)
    (hq : D.ECR1 Q.key) :
    B.S.connectedValue P.factor.param (P.eq ▸ B.packet P.key) h =
      B.S.connectedValue Q.factor.param (Q.eq ▸ B.packet Q.key) k := by
  obtain ⟨b,c,hb,hc,e⟩ := link
  exact ((D.stableAt P.key P.eq hp).ecr b h hb).symm.trans
    (e.trans ((D.stableAt Q.key Q.eq hq).ecr c k hc))

theorem PrincipalLink.image (link : P.PrincipalLink D Q h k) : Q.PrincipalImage D k := by
  obtain ⟨_,c,_,hc,_⟩ := link
  exact ⟨c,hc⟩

theorem PrincipalLink.common (e : Q.key = P.key) (hp : D.ECR1 P.key) (hq : D.ECR1 Q.key)
    (hi : P.PrincipalImage D h) : P.PrincipalLink D Q h (Q.fromKey e (P.atKey rfl h)) :=
  P.common_match D Q e hp hq h hi

end Side

namespace Transfers
variable {s t : A (B.P x).I}

/-- Only a single pair at each representative is needed for the exchange. -/
def Exchanges (x : Key K) (s t : A (B.P x).I) : Prop :=
  ∀ f, D.OverlapTest x s f → ∃ (h : (D.E x s).Tests) (k : (D.E x t).Tests),
    (D.E x s).Matches f h ∧ (D.E x t).Matches f k ∧
    (D.choice x s).pos.PrincipalLink D (D.choice x t).neg h.1 k.2 ∧
    (D.choice x s).neg.PrincipalLink D (D.choice x t).pos h.2 k.1

variable {D}

theorem Exchanges.of_keys (pos : (D.choice x t).pos.key = (D.choice x s).neg.key)
    (neg : (D.choice x t).neg.key = (D.choice x s).pos.key)
    (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
    (swap : ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
      (D.choice x s).pos.PrincipalImage D h.1 → (D.choice x s).neg.PrincipalImage D h.2 →
      (D.E x t).Matches f ((D.choice x t).pos.fromKey pos ((D.choice x s).neg.atKey rfl h.2),
        (D.choice x t).neg.fromKey neg ((D.choice x s).pos.atKey rfl h.1))) :
    D.Exchanges x s t := by
  rintro f ⟨hf,h,hm,u,v⟩
  exact ⟨h,_,hm,swap f hf h hm u v,.common neg hp (neg.symm ▸ hp) u,.common pos hn (pos.symm ▸ hn) v⟩

private theorem factor_first (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
    (s : A (B.P x).I) : D.ECR1 (D.choice x s).pos.key ∧ D.ECR1 (D.choice x s).neg.key := by
  have deg := ((localFactors B).2.2 D x s).1
  exact ⟨first _ (deg ▸ Nat.le_add_right _ _),first _ (deg ▸ Nat.le_add_left _ _)⟩

theorem OrderedCuts.KernelRows.independent {Y : D.OrderedCuts x t} (H : Y.KernelRows)
    (geo : Geometry Y) (hp : D.ECR1 (D.choice x t).pos.key) (hn : D.ECR1 (D.choice x t).neg.key)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) t f) {h k : (D.E x t).Tests}
    (hh : (D.E x t).Matches f h) (hk : (D.E x t).Matches f k) :
    (D.E x t).value h = (D.E x t).value k := by
  have eq (q : (D.E x t).Tests) (hm : (D.E x t).Matches f q) :
      Y.sourceVector f = ∑ j : Fin 1, Y.targetVector q := by
    apply (Y.matchesSum_iff geo hf (fun _ : Fin 1 => q)).mp
    rw [MatchesSum, Fin.sum_univ_one]
    exact hm
  simpa only [Fin.sum_univ_one] using H.sum_eq hp hn (fun _ : Fin 1 => h) (fun _ : Fin 1 => k)
    ((eq h hh).symm.trans (eq k hk))

/-- Transport a comparison while retaining the ordered transfer at the initial
representative. Equal component classes alone only transport the packet side. -/
theorem Exchanges.compare (ex : D.Exchanges x s t)
    (he : (B.P x).family.centralRelations.mkQ s = (B.P x).family.centralRelations.mkQ t)
    (hd : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
    {Y : D.OrderedCuts x t} (geo : Geometry Y) (ker : Y.KernelRows)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (cmp : ∀ f, D.OverlapTest x t f → ∃ k, (D.E x t).Matches f k ∧
      (D.E x t).value k = B.S.distribution (B.P x) Q t f) :
    ∀ f, D.OverlapTest x s f → ∃ h, (D.E x s).Matches f h ∧
      (D.E x s).value h = B.S.distribution (B.P x) Q s f := by
  intro f hf
  obtain ⟨h,k,hh,hk,l,m⟩ := ex f hf
  have ht : B.S.Support (B.P x) t f := by
    intro ev
    have det : (B.P x).family.det s = (B.P x).family.det t :=
      congrArg ((B.P x).family.evenDet (hd ev)) he
    simpa only [GoodFamily.plus,LinearMap.mem_ker,det] using hf.1 ev
  obtain ⟨hp,hn⟩ := factor_first first s
  obtain ⟨hp',hn'⟩ := factor_first first t
  have val : (D.E x s).value h = (D.E x t).value k := by
    exact (congrArg₂ (· * ·) (l.value hp hn') (m.value hn hp')).trans (mul_comm _ _)
  obtain ⟨k',hk',v⟩ := cmp f ⟨ht,k,hk,m.image,l.image⟩
  refine ⟨h,hh,val.trans ((ker.independent geo hp' hn' ht hk hk').trans (v.trans ?_))⟩
  simp only [ECR.Spectrum.distribution,map_add,he]

end Transfers
end Langlands.Endoscopy.Classification.PacketTable
