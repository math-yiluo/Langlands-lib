import Langlands.Endoscopy.CoTempered.StarDistributionTable
import Langlands.Endoscopy.CoTempered.StarJacquetTableProof

/-! # Normalization at the endpoints and the recursive comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests
open scoped Classical
universe t v k i g r o a w u z
open StarOrdinaryTransfer StarTableDiagrams HarmonicAnalysis
set_option maxHeartbeats 8000000
namespace StarDistributionTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

private theorem pieces (B : PacketTable.{t,v,k,i,g,r,o} K) (H : B.C.G) :
    B.S.ComponentTests H := by
  let L := B.Y.group H
  have hc : IsLocallyConstant (B.S.component H) := by
    change IsLocallyConstant (fun z : L.X => if z ∈ L.identity then (0 : ZMod 2) else 1)
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    by_cases hz : z ∈ L.identity
    · refine ⟨L.identity, L.identity.isOpen, hz, fun y hy => ?_⟩
      simp [hz, show y ∈ L.identity from hy]
    · refine ⟨(L.identity : Set L.X)ᶜ, L.identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
      simp [hz, show y ∉ L.identity from hy]
  constructor
  · intro f d
    refine ⟨hc.comp₂ (SchwartzBruhat.locallyConstant f)
      (fun c y => if c = d then y else 0), (SchwartzBruhat.hasCompactSupport f).mono ?_⟩
    intro z hz hzero
    apply hz
    change f.val z = 0 at hzero
    simp [hzero]
  · intro f f₁ f₂ h π
    have e : (f : SchwartzBruhat L.X) = (f₁ : SchwartzBruhat L.X) + (f₂ : SchwartzBruhat L.X) :=
      Subtype.ext (funext h)
    exact (congrArg (L.theta π) e).trans (map_add _ _ _)

private theorem separates (h : LocalIndependenceStatement.{t,v,k,i,g,r,o})
    (w : TableIrr B →₀ ℂ) (hw : ∀ j : Tests B, evaluation j w = 0) : w = 0 := by
  ext ⟨H,π⟩
  let L := B.Y.group H
  let E : Distribution L.X →ₗ[ℂ] (SchwartzBruhat L.X → ℂ) :=
    { toFun := fun D => D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : Function.Injective E := fun _ _ h => LinearMap.ext fun f => congrFun h f
  have hi : LinearIndependent ℂ (B.S.theta H) := (h.1 L).map' E (LinearMap.ker_eq_bot.mpr he)
  have z : Finsupp.lcomapDomain (R := ℂ) (tableFiber B H) (tableFiber B H).injective w = 0 := by
    apply B.S.realize_injective hi
    rw [map_zero]
    funext f
    by_cases he : B.C.kind H = .evenO
    · obtain ⟨f₁,f₂,h₁,h₂,ha⟩ := (pieces B H).split 0 f
      rw [B.S.realize_add_test ha]
      exact (congrArg₂ (· + ·) (hw ⟨⟨H,f₁⟩,fun _ => ⟨_,h₁⟩⟩)
        (hw ⟨⟨H,f₂⟩,fun _ => ⟨_,h₂⟩⟩)).trans (add_zero _)
    · exact hw ⟨⟨H,f⟩,fun e => (he e).elim⟩
  exact DFunLike.congr_fun z π

private theorem off_group {H G : B.C.G} (hne : H ≠ G)
    (f : B.S.Test H) (v : B.S.Irr G →₀ ℂ) :
    eval (B := B) ⟨H,f⟩ (includeRank (tableFiber B G) v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p c =>
    rw [includeRank,Finsupp.linearCombination_single,map_smul]
    have z : Finsupp.lcomapDomain (R := ℂ) (tableFiber B H) (tableFiber B H).injective
        (Finsupp.single (tableFiber B G p) (1 : ℂ)) = 0 := by
      ext q
      exact Finsupp.single_eq_of_ne (fun e => hne (congrArg Sigma.fst e))
    change c • B.S.realize H (Finsupp.lcomapDomain (R := ℂ) (tableFiber B H)
      (tableFiber B H).injective (Finsupp.single (tableFiber B G p) 1)) f = 0
    rw [z,map_zero,Pi.zero_apply,smul_zero]

private theorem connected {x : Key K} {P : ECR.Parameter.{t,v,k,i} B.C}
    (e : B.P x = P) (ha : (B.P x).sArthur = 0) (f : B.S.ConnectedTest P.group) :
    MixedStable.ordinary B P.group f (vec B x) =
      B.S.connectedValue P (e ▸ B.packet x) f := by
  subst P
  change _ * B.S.realize _ (Finsupp.lcomapDomain _ _ (packet _ _)) f.val = _
  rw [project_packet,Spectrum.connectedValue,Spectrum.distribution,ha]
  simp only [PairedPacket.packetVector,map_sum,Finset.sum_apply,zero_add,map_zero,
    AddChar.map_zero_eq_one,one_smul,one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (B.S.realize_single ((B.packet x).label j) 1 f.val).trans (one_mul _)

private theorem project_rank {I U : Type*} (s : I ↪ U) (v : I →₀ ℂ) :
    Finsupp.lcomapDomain (R := ℂ) s s.injective (includeRank s v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single p c =>
    rw [includeRank, Finsupp.linearCombination_single, map_smul, Finsupp.lcomapDomain_apply,
      Finsupp.comapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem expand {C : Catalog.{t,v,k}} {S : Spectrum.{t,v,k,g,r} C} {H : C.G} {n : ℕ} {f : S.Test H} {k : Fin n → S.Test H}
    {c : Fin n → ℂ} (h : ∀ π, S.theta H π f = ∑ j, c j * S.theta H π (k j)) (v : S.Irr H →₀ ℂ) :
    S.realize H v f = ∑ j, c j * S.realize H v (k j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  | single p d =>
    simp only [S.realize_single, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]


private theorem piece_of_support {P : ECR.Parameter.{t,v,k,i} B.C} {s : A P.I} {f : B.S.Test P.group}
    (h : B.S.Support P s f) : Piece (B := B) f := by
  intro he
  refine ⟨P.family.det s,?_⟩
  intro z hz
  by_cases hs : P.family.det s = 0
  · apply (h he).1 hs z
    intro hi
    exact hz (by rw [Spectrum.component,ite_eq_left hi,hs])
  · apply (h he).2 hs z
    by_contra hi
    have h1 : P.family.det s = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hs
    exact hz (by rw [Spectrum.component,ite_eq_right hi,h1])

variable {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {b : Tests B → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ} {x : Key K} {s : A (B.P x).I} {u : X} {v : Y}

private theorem value (x : Key K) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) :
    (↑(B.C.kind (B.P x).group).index : ℂ) * B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) f =
      B.S.realize (B.P x).group ((B.packet x).packetVector ((B.P x).family.centralRelations.mkQ s)) f := by
  rw [B.S.distribution_shift, ← B.S.weightedValue_single (B.packet x), B.S.weightedValue_eq]
  rfl

private theorem formula (h : Matched D b x s u v) (e : Endpoints D x s u v)
    (hr : D.ECR2 x) (f : B.S.Test (B.P x).group) (hf : Piece (B := B) f)
    (hs : B.S.Support (B.P x) (s + (B.P x).sArthur) f) :
    b ⟨⟨_,f⟩,hf⟩ u v = (↑(B.C.kind (B.P x).group).index : ℂ) *
      B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) f := by
  obtain ⟨n,c,k,l,hk,hl,hb⟩ := h f hf hs
  obtain ⟨hu,hv,hn,hp⟩ := e
  rw [hb,value (B := B),expand (S := B.S) hk]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨supp,matching⟩ := hl j
  have m : (side D x s).value (l j) = B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) (k j) :=
    hr _ _ supp _ matching
  rw [hu,hv,← value (B := B), ← m]
  exact congrArg (c j * ·) (congrArg (_ * ·) (congrArg₂ (· * ·)
    (connected (choice D x s).pos.eq hp (l j).1) (connected (choice D x s).neg.eq hn (l j).2)))

private theorem count_eq {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) :
    (σ.param M).count (ρ,d) = (Finset.univ.filter fun j => C.row.label j = (ρ,d)).card := by
  rw [TableOcc.param,funext C.source,Multiset.count_map,Finset.card_def,Finset.filter_val]
  simp only [eq_comm]

private structure AtKey (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (x : Key K) : Prop where
  arthur : (B.P x).sArthur = 0
  ecr : D.ECR2 x
  pair : B.PairingBijection x
  simple : (B.packet x).MultiplicityFree
  independent : B.Independent x
  component : B.C.kind (B.P x).group = .evenO → B.S.ComponentTests (B.P x).group ∧
    ∃ d : B.S.DetTwist (B.P x).group, Nonempty (B.Action x d)

private def RangeData (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (N : ℕ) : Prop :=
  ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → AtKey D x

private theorem rangeData (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (ht : L.ComponentTemperedInput G) (hp : StarTablePairings L G)
    (hi : LocalIndependenceStatement.{t,v,k,i,g,r,o})
    (ha : ∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → (L.table K).EvenAction x) :
    RangeData (L.transfer K) G.degree := by
  rintro ⟨H,rfl,φ⟩ hx tx
  obtain ⟨hc,hs⟩ := ht H hx φ tx
  refine ⟨PacketTable.sArthur_eq_zero hc.1.1 tx, hc.2.2, hp H hx φ tx,
    ((L.table _).componentSubset_iff _).mp hs |>.1, hi.2 _ _, ?_⟩
  intro he
  obtain ⟨_,d,_,_,hd⟩ := ha (H.key φ) hx tx he
  exact ⟨(L.table _).splitComponentTests _, d, hd⟩

private theorem source (h : Matched D b x s u v) (e : Endpoints D x s u v)
    (hc : Concentration b x s u v) (hx : AtKey D x) (j : Tests B) :
    b j u v = evaluation j (includeRank (tableFiber B (B.P x).group)
      ((B.packet x).packetVector ((B.P x).family.centralRelations.mkQ s))) := by
  rcases j with ⟨⟨H,f⟩,hf⟩
  by_cases rank : H = (B.P x).group
  · subst H
    change _ = B.S.realize _ (Finsupp.lcomapDomain _ _ _) _
    rw [project_rank]
    by_cases hs : B.S.Support (B.P x) (s + (B.P x).sArthur) f
    · exact (formula h e hx.ecr f hf hs).trans (value (B := B) x s f)
    have he : B.C.kind (B.P x).group = .evenO := by
      by_contra ne
      exact hs (fun h => (ne h).elim)
    obtain ⟨d,hd⟩ := hf he
    have hd' : d ≠ (B.P x).family.det s := by
      rintro rfl
      exact hs ((B.S.support_shift _ _ _).mpr (B.S.support_of_component hd))
    rw [(show ∀ a b : ZMod 2, a ≠ b → a = b + 1 by decide) _ _ hd'] at hd
    obtain ⟨_,t,⟨act⟩⟩ := hx.component he
    rw [hc.2 he f hf hd,PairedPacket.packetVector,
      ← B.S.weightedValue_eq (B.packet x) (fun π => Finsupp.single π 1),act.vanish t.commutes_single s hd]
  · exact (hc.1 _ rank).trans (off_group rank f _).symm

variable {Z : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac)}

private def readFactor (h : RangeData D N) (b : Factor.{t,v,k,i,g,r,o,w,z} M N jac) :
    StarJacquetFactor.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z} B.S where
  P := B.P b.x
  Q := B.P b.y
  L := B.packet b.x
  M := B.packet b.y
  copies := b.copies
  simple := (h b.y b.hy b.ty).simple
  index := ((h b.y b.hy b.ty).pair.2 1).choose
  U := TableIrr B
  F := jac b.ρ b.d
  src := tableFiber B (B.P b.x).group
  tgt := tableFiber B (B.P b.y).group
  A := b.A
  start := b.start
  finish := b.finish
  ε := b.ε
  sign := b.sign
  top := b.top
  above := b.above

private theorem transfer
    (hi : LocalIndependenceStatement.{t,v,k,i,g,r,o}) (h : RangeData D N)
    {x y : Key K} (hx : AtKey D x) (hy : AtKey D y)
    {J : Module.End ℕ (TableIrr B →₀ ℕ)} {copies : Finset (B.P x).I}
    {s : A (B.P x).I} {s' : A (B.P y).I} (hs : Split D Z x y J copies s s') :
    ∃ n ∈ readFactor h '' Z, ∃ p ∈ readFactor h '' Z,
      Nonempty (StarDistributionFactors.Transfer (B.packet x) (B.packet y) J (tableFiber B (B.P x).group)
        (tableFiber B (B.P y).group) copies s s' n p) := by
  obtain ⟨n,hn,p,hp,nx,px,ny,py,kn,kp,b,descent,hc,ts,tt⟩ := hs
  have e₀ : Endpoints D x s (X := n.A.stable) (Y := p.A.stable)
      ⟨_,n.start⟩ ⟨_,p.start⟩ := by
    unfold Endpoints
    dsimp only
    rw [← nx, ← px]
    exact ⟨rfl,rfl,(h _ n.hx n.tx).arthur,(h _ p.hx p.tx).arthur⟩
  have e₁ : Endpoints D y s' (X := n.A.stable) (Y := p.A.stable)
      ⟨_,n.finish⟩ ⟨_,p.finish⟩ := by
    unfold Endpoints
    dsimp only
    rw [← ny, ← py]
    exact ⟨rfl,rfl,(h _ n.hy n.ty).arthur,(h _ p.hy p.ty).arthur⟩
  refine ⟨_,Set.mem_image_of_mem _ hn,_,Set.mem_image_of_mem _ hp,⟨{
    negative := kn
    positive := kp
    R := ULift.{max (r+1) g v} (Tests B)
    eval := fun j => evaluation j.down
    separates := ?_
    pair := fun j => b j.down
    descent := ?_
    source := ?_
    target := ?_ }⟩⟩
  · intro u v huv
    apply sub_eq_zero.mp
    apply separates hi
    intro j
    rw [map_sub,sub_eq_zero]
    exact congrFun huv ⟨j⟩
  · intro j s t
    obtain ⟨n,q,c,hu,hv⟩ := descent j.down s t
    exact ⟨n,fun l => ⟨q l⟩,c,hu,hv⟩
  · intro j
    have h0 := source ts e₀ hc hx j.down
    rw [PairedPacket.packetVector,map_sum] at h0
    simpa only [map_smul,includeRank,Finsupp.linearCombination_single,one_smul] using! h0
  · intro v hv f hf
    have hpiece := piece_of_support hf
    exact (hv ⟨⟨⟨_,f⟩,hpiece⟩⟩).symm.trans (formula tt e₁ hy.ecr f hpiece hf)

private theorem kind_of_family (B : PacketTable.{t,v,k,i,g,r,o} K)
    {x y : Key K} (h : x.G.SameFamily y.G) :
    B.C.kind (B.P x).group = B.C.kind (B.P y).group := by
  rw [B.kind,B.kind,B.group_eq,B.group_eq]
  generalize x.G = X, y.G = Y at h ⊢
  cases X <;> cases Y <;> simp_all [Index.SameFamily,Index.kind]

end StarDistributionTable

open StarDistributionTable
set_option maxHeartbeats 6000000 in
theorem starDistributionTable : StarDistributionTableStatement.{t,v,k,i,g,r,o,a,w,u,z} := by
  intro factors desc bound split hi twist V _ _ L G K ht hp B
    E _ _ W _ D M signs reg act jac actual σ ρ d range _ _ C _ row
  obtain ⟨Z,closed,outer⟩ := row
  have h := rangeData L G ht hp hi act
  have step : ∀ b ∈ readFactor h '' Z, 1 < b.copies.card → StarDistributionFactors.Step b (readFactor h '' Z) := by
    rintro _ ⟨b,hb,rfl⟩ big
    have hx := h b.x b.hx b.tx
    have hy := h b.y b.hy b.ty
    obtain ⟨induce,recursion⟩ := closed b hb big
    refine ⟨induce,hx.simple,hx.pair.1,hy.independent,?_,?_⟩
    · intro he
      have he' := (kind_of_family B b.same).trans he
      obtain ⟨_,s,_,_,⟨hs⟩⟩ := act _ b.hx b.tx he'
      obtain ⟨_,t',_,_,⟨ht'⟩⟩ := act _ b.hy b.ty he
      exact (twist D signs jac actual _ _ (reg _ b.hx b.tx he') (reg _ b.hy b.ty he)
        s t' b.ρ b.d b.copies.card).2 hs ht'
    · intro s one
      obtain ⟨s',det,ts⟩ := recursion s one
      exact ⟨s',det,transfer hi h hx hy ts⟩
  obtain ⟨T,recur,compare⟩ := (factors desc bound split _ step).2
  have hx := h σ.key range σ.tempered
  have hy := h C.key ((StarTableData.degree_le C).trans range) C.tempered
  refine ⟨T,recur,?_⟩
  intro x
  unfold TableShortening.matrix
  rw [count_eq C]
  exact compare (B.packet σ.key) (B.packet C.key) (jac ρ d) _ _ _ x (project C.row.f x)
    (transfer hi h hx hy (outer x))

end Langlands.Endoscopy.CoTempered
