import Langlands.Endoscopy.Classification.LocalAubertConnectedOverlap
import Langlands.Endoscopy.Classification.LocalReferenceInstallation
import Langlands.Endoscopy.Tempered.GeneratorAction

/-! # Degree bounds for comparison on the installed table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a t l b d e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace PacketTable
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- A tempered part of a non-tempered parameter omits an entire block
of Arthur dimension at least two, even after the endoscopic twist. -/
theorem Side.tempered_degree_gap {M : Multiset B.C.Block} (q : B.Side x M)
    (le : M ≤ (B.P x).blocks) (hp : ∀ y, B.Presents y)
    (nt : ¬ x.G.Tempered x.ψ) (temp : q.key.G.Tempered q.key.ψ) :
    q.key.G.degree + 2 ≤ x.G.degree := by
  obtain ⟨b,hb,ne⟩ : ∃ b ∈ (B.P x).blocks, B.C.arthurDim b ≠ 1 := by
    by_contra! h
    exact nt ((hp x).2.mpr h)
  have omitBlock : b ∉ M := by
    intro h
    apply ne
    rw [← B.twist_arthur _ q.factor.isCharacter b]
    apply (hp q.key).2.mp temp
    rw [q.eq,q.factor.twisted]
    exact Multiset.mem_map_of_mem _ h
  obtain ⟨N,hN⟩ := exists_add_of_le le
  rw [hN,Multiset.mem_add] at hb
  obtain ⟨L,hL⟩ := Multiset.exists_cons_of_mem (hb.resolve_left omitBlock)
  have dim : Generic.TwistDimensions B.C := fun η h _ z =>
    ⟨B.twist_dim η h z,B.twist_arthur η h z⟩
  have two : 2 ≤ B.C.dim b := by
    have ha := B.C.arthurPos b
    exact Nat.mul_le_mul (B.C.lPos b) (show 2 ≤ B.C.arthurDim b by omega)
  rw [← B.degree q.key, ← B.degree x,q.eq,Generic.factor_dimension dim,hN,hL]
  simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.map_cons,
    Multiset.sum_add, Multiset.sum_cons]
  omega

/-- Second countability in the connected principal chart suffices for
regularity of Haar measure on the whole positive-degree group. -/
theorem regular_of_principal (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (pos : 0 < x.G.degree) (count : SecondCountableTopology (B.group x).identity.toSubgroup) :
    (B.group x).haar.Regular := by
  let L := B.group x
  let H := L.identity.toSubgroup
  let _ : H.FiniteIndex := by
    constructor
    change (B.group x).identity.toSubgroup.index ≠ 0
    rw [B.components _ (by rw [B.group_eq]; exact pos)]
    cases B.C.kind (B.P x).group <;> decide
  let _ : SecondCountableTopology H := count
  let e (q : L.X ⧸ H) : H → L.X := fun h => q.out * h.val
  have o (q) : Topology.IsOpenEmbedding (e q) :=
    (Homeomorph.mulLeft q.out).isOpenEmbedding.comp L.identity.isOpen.isOpenEmbedding_subtypeVal
  let _ : ∀ q, SecondCountableTopology (Set.range (e q)) :=
    fun q => (o q).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology L.X := by
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (fun q => (o q).isOpen_range) ?_
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    let q : L.X ⧸ H := QuotientGroup.mk z
    have h : q.out⁻¹ * z ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact ⟨q,⟨q.out⁻¹ * z,h⟩,mul_inv_cancel_left q.out z⟩
  change L.haar.Regular
  infer_instance

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Comparisons for positive degree. In the tempered case the principal
comparisons concern the chosen factors. Outside it the ambient principal
comparison suffices together with strictly smaller connected comparisons. -/
structure PositiveComparisons (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : Prop where
  ordered : ∃ cl, U.Endoscopic D x h c cl
  tempered : x.G.Tempered x.ψ →
    (B.C.kind (B.P x).group = .evenO →
      SecondCountableTopology (B.group x).identity.toSubgroup ∧
        ECR.Spectrum.GeneratorVanish (B.packet x)) ∧
    (∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,d,e} D x s, C.ProductTests) ∧
    ∀ s, let q := D.choice x s
      (0 < q.pos.key.G.degree → U.NormalizedPrincipal D q.pos.key) ∧
      (0 < q.neg.key.G.degree → U.NormalizedPrincipal D q.neg.key)
  outside : ¬ x.G.Tempered x.ψ →
    (∃ T, U.Principal D x h c T ∧ U.Normalized D x T) ∧
    ∀ s, let q := D.choice x s
      (∀ h c, 0 < q.pos.key.G.degree → q.pos.key.G.degree + 2 ≤ x.G.degree →
        q.pos.key.G.Tempered q.pos.key.ψ →
        U.ConnectedOverlap.{u,v,w,i,g,r,o,a,l,b,d,e} D q.pos.key h c) ∧
      (∀ h c, 0 < q.neg.key.G.degree → q.neg.key.G.degree + 2 ≤ x.G.degree →
        q.neg.key.G.Tempered q.neg.key.ψ →
        U.ConnectedOverlap.{u,v,w,i,g,r,o,a,l,b,d,e} D q.neg.key h c)

variable {B' : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K}
    (R : B'.GeometricOperators.{u,v,w,i,g,r,o,t} F)
    (V : B'.AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} n)
    (A : B'.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})

theorem at_degree_characters (he : V.J = B'.duality R.operators.models)
    (hp : ∀ y, B'.Presents y) (out : V.AssignedOutside)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (overlap : x.G.Tempered x.ψ → A.row.TemperedThrough n)
    (lower : ¬ x.G.Tempered x.ψ → ∀ y : Key K, y.G.degree + 2 ≤ x.G.degree →
      y.G.Tempered y.ψ → A.row.ECR1 y ∧ A.row.ECR2 y)
    (rank : x.G.degree = 0 → R.ZeroRank x)
    (positive : 0 < x.G.degree →
      (∀ y : Key K, y.G.degree = 0 → R.ZeroRank y) ∧ V.Star ∧
        V.PositiveComparisons.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} A.row x h c) :
    (V.source x h c).Prescribed V.J ∧ B'.Paired x ∧ A.row.ECR1 x ∧ A.row.ECR2 x ∧
      A.PointECR1 x ∧ A.PointECR2 x ∧
      ((B'.packet (V.source x h c).swap.original).MultiplicityFree → (B'.packet x).MultiplicityFree) := by
  rcases Nat.eq_zero_or_pos x.G.degree with zero | pos
  · have temp := (V.zero_assignment R he zero (rank zero) h c).1
    obtain ⟨pr,pa,h₁,h₂,p₁,p₂,m⟩ :=
      V.zero_characters R he zero (rank zero) A h c (hp x) (overlap temp)
    exact ⟨pr,pa,h₁,h₂,p₁,p₂,fun _ => m⟩
  obtain ⟨ranks,hs,data⟩ := positive pos
  obtain ⟨cl,ord⟩ := data.ordered
  let X := V.source x h c
  have hv := R.virtual V he
  have idx := (localIndex R.endpoint).2.2.2 A x
  suffices res : X.Assigned V.J ∧ B'.Paired x ∧ A.row.ECR1 x ∧ A.row.ECR2 x by
    obtain ⟨ass,paired,one,two⟩ := res
    exact ⟨X.prescribed_of_assignment V.J ass (hs _ _ _) (hv _ _ _), paired,one,two,
      idx.1.mpr one,idx.2.1.mpr two,
      X.free_of_assignment V.J ass⟩
  by_cases temp : x.G.Tempered x.ψ
  · have ht := overlap temp
    obtain ⟨tests,charts,pr⟩ := data.tempered temp
    obtain ⟨one,two,free⟩ := ht x h temp
    refine ⟨V.assigned_of_products A.row hp ht h c temp (hs _ _ _) (hv _ _ _) ?_ charts ord,
      ⟨hp x, fun _ _ => character_sign _ _⟩,one,two⟩
    constructor
    · intro kind
      have act := (evenAction_iff_generators (B := B') (x := x) free
        (fun k => B'.regular_of_principal x pos (tests k).1)
        (fun _ hz => (Nat.ne_of_gt pos hz).elim)).mpr (fun k => (tests k).2)
      obtain ⟨_,t,_,_,a⟩ := act kind
      exact ⟨t,a⟩
    · have extend (y : Key K) (p : 0 < y.G.degree → V.NormalizedPrincipal A.row y) :
          V.NormalizedPrincipal A.row y := by
        rcases Nat.eq_zero_or_pos y.G.degree with zero | nz
        · exact V.zero_principal R he zero (ranks y zero) A.row ht
        exact p nz
      exact fun s => ⟨extend _ (pr s).1,extend _ (pr s).2⟩
  · obtain ⟨⟨T,pr,norm⟩,sides⟩ := data.outside temp
    have ass := out x h c temp
    refine ⟨ass,V.character_at A.row h c (hp x) ass (hs _ _ _) (hv _ _ _) pr norm ord ?_⟩
    intro s
    let q := A.row.choice x s
    have split := Generic.split_blocks (P := B'.P x) s
    have left := q.pos.tempered_degree_gap (by rw [← split]; exact le_self_add) hp temp
    have right := q.neg.tempered_degree_gap (by rw [← split]; exact le_add_self) hp temp
    exact ⟨V.side_of_characters R A.row he ranks hp out hs h c _ _
        (fun _ ty y le => lower temp y ((Nat.add_le_add_right le 2).trans (left ty)))
        (fun nz ty => (sides s).1 _ _ nz (left ty) ty),
      V.side_of_characters R A.row he ranks hp out hs h c _ _
        (fun _ ty y le => lower temp y ((Nat.add_le_add_right le 2).trans (right ty)))
        (fun nz ty => (sides s).2 _ _ nz (right ty) ty)⟩

theorem at_degree (he : V.J = B'.duality R.operators.models)
    (hp : ∀ y, B'.Presents y) (out : V.AssignedOutside)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (overlap : x.G.Tempered x.ψ → A.row.TemperedThrough n)
    (lower : ¬ x.G.Tempered x.ψ → ∀ y : Key K, y.G.degree + 2 ≤ x.G.degree →
      y.G.Tempered y.ψ → A.row.ECR1 y ∧ A.row.ECR2 y)
    (old : (B'.packet (V.source x h c).swap.original).MultiplicityFree)
    (rank : x.G.degree = 0 → R.ZeroRank x)
    (positive : 0 < x.G.degree →
      (∀ y : Key K, y.G.degree = 0 → R.ZeroRank y) ∧ V.Star ∧
        V.PositiveComparisons.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} A.row x h c) :
    (V.source x h c).Prescribed V.J ∧ B'.Paired x ∧ A.row.ECR1 x ∧ A.row.ECR2 x ∧
      A.PointECR1 x ∧ A.PointECR2 x ∧ (B'.packet x).MultiplicityFree := by
  obtain ⟨pr,pa,h₁,h₂,p₁,p₂,m⟩ :=
    V.at_degree_characters R A he hp out h c overlap lower rank positive
  exact ⟨pr,pa,h₁,h₂,p₁,p₂,m old⟩

end AubertFamily
end PacketTable

end Langlands.Endoscopy.Classification
