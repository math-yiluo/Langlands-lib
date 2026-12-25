import Langlands.Endoscopy.CoTempered.SwapPresentation
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Classification.SwapReindex
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof

/-! # Application of block reindexing to a whole Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet Packet.BlockProjection
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u t v k i g r o l

namespace SwapPresentation
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {c : Option (QuadraticWeilLift F E)}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {s : Equiv.Perm B.C.Block}

/-- The conjugate-dual character formula is symmetric in the two special
linear variables. -/
private theorem commutes (C : BlockParameters B c) (M : B.BlockModels C.rep)
    (h : ExchangesAt B x s)
    (ind : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) (b : B.C.Block) :
    B.C.dualConj (s b) = s (B.C.dualConj b) := by
  let e := M.weil x.G x.field_eq
  have tr (j : B.C.Block) (w : x.G.Weil) (a d : SL₂) :
      Matrix.trace ((B.block x.G x.field_eq (B.C.dualConj j)).val ((w,a),d)).val =
        Matrix.trace ((B.block x.G x.field_eq j).val
          ((e.symm (blockAction c (e w))⁻¹,a⁻¹),d⁻¹)).val := by
    obtain ⟨z,rfl⟩ := e.symm.surjective w
    rw [e.apply_symm_apply]
    exact (M.trace _ _ _ z a d).trans ((C.dual j z a d).trans (M.trace _ _ _ _ _ _).symm)
  apply ind.injective
  funext ⟨⟨w,a⟩,d⟩
  dsimp only
  rw [tr, h.trace, h.trace, tr]

private theorem original_eq (d : B.Swap x) (f : B.Swap y) (h : x = y) :
    d.original = f.original := by
  subst y
  have he : d.φ = f.φ := by
    apply Subtype.ext
    rw [← swapClass_swapClass d.φ.val, d.swapped, ← f.swapped, swapClass_swapClass]
  exact congrArg (fun φ : x.G.Param => (⟨x.G,x.field_eq,φ⟩ : Key K)) he

private theorem pad_commute {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : ι ↪ κ) (b : ι' ↪ κ') (f : ι ≃ ι') (g : κ ≃ κ')
    (h : ∀ j, g (a j) = b (f j)) (z : A ι) :
    pad g.toEmbedding (pad a z) = pad b (pad f.toEmbedding z) := by
  have he : (∑ j, z j • e j) = z := by funext j; simp [Finset.sum_apply, e]
  rw [← he]
  simp only [map_sum, map_smul, pad_e, Equiv.toEmbedding_apply, h]

private theorem reindex (d : B.Swap x) (h : SwapComponent s d)
    (a : (B.P x).I ≃ (B.P d.original).I)
    (ha : ∀ j, (B.P d.original).block (a j) = s ((B.P x).block j))
    (iso : ∀ j k, (B.P x).family.iso.r j k ↔ (B.P d.original).family.iso.r (a j) (a k))
    (dim : ∀ j, (B.P x).family.dim j = (B.P d.original).family.dim (a j))
    (z : A (B.P x).I) :
    d.quotient ((B.P x).family.centralRelations.mkQ z) =
      (B.P d.original).family.centralRelations.mkQ (pad a.toEmbedding z) :=
  (show d.Blocks from ⟨a, iso, dim, fun j => h _ _ (ha j)⟩).quotient_mkQ z

end SwapPresentation
open SwapPresentation

set_option maxHeartbeats 2000000 in
/-- `SwapPresentationStatement` follows from the reindexing of good
occurrences recorded in `SwapLabelsStatement`. -/
theorem swapPresentationOf (labels : SwapLabelsStatement.{t,v,k,i,g,r,o}) :
    SwapPresentationStatement.{u,t,v,k,i,g,r,o,l} := by
  intro p _ F E c V _ _ K B C M s pres ex ind
  constructor
  · intro x φ ht hs
    obtain ⟨_,_,_,a,ha,hi,hd⟩ := labels x φ s hs (pres x) (pres _) (ex x) (ind x)
    let d := PacketTable.Swap.ofReindex (B := B) (x := x) φ ht hs a hi
    let D : d.Blocks := PacketTable.Swap.blocksOfReindex (B := B) (x := x) φ ht hs a hi hd
    refine ⟨d,rfl,fun j k hk => (D.gen j).trans ((B.P d.original).family.gen_eq ?_)⟩
    exact (ha j).trans hk.symm
  · intro I x X P Y hX hY
    obtain ⟨inv,dim,bx,a,ha,hi,hd⟩ :=
      labels x X.swap.φ s X.swap.swapped (pres x) (pres _) (ex x) (ind x)
    obtain ⟨_,_,by',b,hb,hj,he⟩ := labels P.residual Y.swap.φ s Y.swap.swapped
      (pres _) (pres _) (ex _) (ind _)
    have dual (j) : B.C.dualConj (s (P.gl j)) = s (P.gl j) := by
      rw [commutes C M (ex x) (ind x), P.selfDual]
    have group : (B.P X.swap.original).group = (B.P x).group :=
      B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
    have good (j : Fin P.t) :
        B.C.goodType (B.P X.swap.original).group (s (P.gl j)) ↔
          B.C.goodType (B.P x).group (P.gl j) := by
      rw [group]
      exact ⟨fun h => inv (P.gl j) ▸ (ex x).good (s (P.gl j)) h, (ex x).good _⟩
    let slots := Equiv.subtypeEquivRight good
    let places := ((Equiv.sumCongr b.symm (Equiv.prodCongr slots (Equiv.refl Bool))).trans
      P.places).trans a
    let Q : B.Presentation X.swap.original := {
      residual := Y.swap.original
      same := P.same
      t := P.t
      gl := s ∘ P.gl
      selfDual := dual
      balance := by simpa only [Function.comp_apply, dim] using P.balance
      boundary := by
        intro h v
        rw [Function.comp_apply, dim]
        exact P.boundary h v
      empty := fun h => original_eq Y.swap X.swap (P.empty h)
      blocks := by
        change (B.P ⟨x.G,x.field_eq,X.swap.φ⟩).blocks =
          (B.P ⟨P.residual.G,P.residual.field_eq,Y.swap.φ⟩).blocks + _ + _
        rw [← bx, ← by', P.blocks, Multiset.map_add, Multiset.map_add,
          Multiset.map_map, Multiset.map_map]
        congr 2
        funext j
        simp only [Function.comp_apply, dual, P.selfDual]
      places := places
      keeps := by
        intro j
        change (B.P X.swap.original).block (a (P.places (.inl (b.symm j)))) = _
        exact (ha _).trans ((congrArg s (P.keeps _)).trans
          ((hb (b.symm j)).symm.trans (congrArg (B.P Y.swap.original).block (b.apply_symm_apply j))))
      inserts := by
        intro j t
        change (B.P X.swap.original).block (a (P.places (.inr (slots j,t)))) = _
        exact (ha _).trans (congrArg s (P.inserts _ _))
    }
    refine ⟨Q,rfl,rfl,fun _ => rfl,?_⟩
    intro z
    refine ⟨pad b.toEmbedding z, ?_, reindex Y.swap hY b hb hj he z⟩
    rw [reindex X.swap hX a ha hi hd]
    apply congrArg (B.P X.swap.original).family.centralRelations.mkQ
    apply pad_commute P.keep Q.keep b a _ z
    intro j
    change a (P.places (.inl j)) = a (P.places (.inl (b.symm (b j))))
    rw [b.symm_apply_apply]

/-- A compatible tempered presentation exists for every swapped Levi. -/
theorem swapPresentation : SwapPresentationStatement.{u,t,v,k,i,g,r,o,l} :=
  swapPresentationOf swapLabels.{t,v,k,i,g,r,o}

end Langlands.Endoscopy.CoTempered
