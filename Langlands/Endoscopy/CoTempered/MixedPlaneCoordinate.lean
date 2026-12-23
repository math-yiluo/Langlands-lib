import Langlands.Endoscopy.CoTempered.MixedInnerPacket
import Langlands.Endoscopy.CoTempered.MixedPlaneFamilyMark

/-! # Tracking the single flip through the ambient comparison and deletion -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet MixedReplacement
open scoped Classical
universe u g r i o w t v k a l
set_option maxHeartbeats 2000000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- The flip of a single good GL factor has determinant equal to its
block dimension modulo two. -/
theorem det_flip {x : Key K} (p : B.Presentation x) (one : p.t = 1) (j : Fin p.t)
    (good : B.C.goodType (B.P x).group (p.gl j)) :
    (B.P x).family.det (p.component p.flipAll) = (B.C.dim (p.gl j) : ZMod 2) := by
  let J := {k // B.C.goodType (B.P x).group (p.gl k)}
  let b : J := ⟨j,good⟩
  have single : (Finset.univ : Finset J) = {b} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Fin.ext (by have := k.val.isLt; have := b.val.isLt; omega))
  have he (k : (B.P x).I) : (B.P x).family.det (Packet.e k) = (B.C.dim ((B.P x).block k) : ZMod 2) := by
    simp [GoodFamily.det, dimParity, Packet.e, ECR.Parameter.family]
  rw [PacketTable.Presentation.component, single, Finset.sum_singleton]
  change (B.P x).family.det (BlockProjection.pad p.keep 0 +
    (1 : ZMod 2) • Packet.e (p.places (.inr (b,false)))) = _
  rw [map_zero, zero_add, one_smul, he, p.inserts]

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (A : MixedPlane R P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (T : MixedPairing.Comparison J P.y P.x)

/-- Odd determinant is preserved when the comparison is used backwards
and the mixed block is then erased. -/
theorem InnerKeys.odd (range : StandardRange B) (hd : B.C.dim (P.q.gl j) = 1)
    (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    (B.P D.z).family.det (A.U.erase (T.move.symm (P.p.component P.p.flipAll))) = 1 := by
  let k : Fin P.p.t := ⟨0,by rw [P.one]; decide⟩
  have hg' : B.C.goodType (B.P P.x).group (P.p.gl k) := by
    rw [P.gl]
    exact (range.sign _ _ P.change _).mp good
  have dim : B.C.dim (P.p.gl k) = 1 := by
    rw [P.gl, ← names.gl, names.dim _ (.inl rfl)]
    rw [P.gl', ← names.gl, names.swap _ (.inl rfl), names.dim _ (.inl rfl)] at hd
    simpa using hd
  rw [A.U.det, ← T.det, AddEquiv.apply_symm_apply, det_flip P.p P.one k hg', dim, Nat.cast_one]

/-- A marked coordinate for the plane, together with the parameter of all
its occurrences. The coordinate records the actual representative before
passing to the component quotient. -/
structure InnerKeys.Coordinate (L : TableLabels B W) where
  ext : MixedTable.Fiber L D.z
  length : c.X.D.b = 1
  coord : (B.P D.z).I
  label : L.label D.z coord = (c.X.block,c.X.D.b)
  erase : A.U.erase (T.move.symm (P.p.component P.p.flipAll)) = Packet.e coord
  param : ∀ π, TableOcc.param L (ext.occ π) = Multiset.replicate 2 (c.X.block,c.X.D.b)

/-- It suffices to read the catalog name of the swapped GL block. No
specific choice between the two isomorphic coordinates is required. -/
theorem InnerKeys.coordinate (range : StandardRange B) (pres : ∀ x, B.Presents x)
    (hd : B.C.dim (P.q.gl j) = 1) (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (L : TableLabels B W) (read : ∀ b, (B.P D.z).block b = names.block (c.X.block,c.X.D.factors.b,1) →
      L.label D.z b = (c.X.block,c.X.D.b)) : Nonempty (D.Coordinate A T L) := by
  obtain ⟨⟨E⟩,card,_,b,erase⟩ := D.fiber L pres hd _ (D.odd A T range hd good)
  have label (k : (B.P D.z).I) : L.label D.z k = (c.X.block,c.X.D.b) := by
    apply read
    rw [D.block, P.gl', ← names.gl, names.swap _ (.inl rfl)]
  refine ⟨⟨E,length_one P j hd,b,label b,erase,?_⟩⟩
  intro π
  change Finset.univ.val.map (L.label D.z) = _
  rw [funext label, Multiset.map_const', Finset.card_val, Finset.card_univ, card]

end Langlands.Endoscopy.CoTempered.MixedPlane
