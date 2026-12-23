import Langlands.Endoscopy.CoTempered.MixedInnerPacket
import Langlands.Endoscopy.CoTempered.MixedInducedSum
import Langlands.Endoscopy.Classification.BinaryPairing

/-! # From the doubled torus weight to the plane surjection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted MixedRealization
open scoped Classical
universe t v k i g r o a u l w
set_option maxHeartbeats 2200000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
    {j : Fin q.t} (D : InnerKeys q j)

/-- Identify the double block directly from good type, before any
representation of the ambient induction has been chosen. -/
theorem InnerKeys.doubleBlock (hd : B.C.dim (q.gl j) = 1)
    (good : B.C.goodType (B.P D.z).group (q.gl j)) :
    BinaryPairing.DoubleBlock (B.P D.z).family := by
  have eq := Restores.filter_good (B.P D.z) (B.C.goodType (B.P D.z).group) (fun _ => Iff.rfl)
  rw [Multiset.filter_eq_self.mpr (by
    intro b hb
    have he : b = q.gl j := by simpa [D.blocks] using hb
    exact he.symm ▸ good), D.blocks] at eq
  refine ⟨?_,fun b => ?_,fun b c => (D.block b).trans (D.block c).symm⟩
  · simpa using (congrArg Multiset.card eq).symm
  · change B.C.dim ((B.P D.z).block b) = 1
    rw [D.block, hd]

/-- A single torus character seen by all members of the plane packet.
No choice of orientation or sign for the reflection is required. -/
structure InnerKeys.Weight where
  index : IndexTwo (B.group D.z).identity.toSubgroup
  χ : (B.group D.z).identity.toSubgroup →* ℂˣ
  smooth : IsOpen (χ.ker : Set (B.group D.z).identity.toSubgroup)
  invariant : ∀ t, χ (index.conjugation t) = χ t
  pairing : B.PairingBijection D.z
  line : ∀ b, (B.group D.z).ContainsLine ((B.packet D.z).label b) χ

variable {D}

/-- The two extensions, with their actual occurrence indexing, give a
joint surjection after reordering and projecting to the residual head. -/
theorem InnerKeys.Weight.joint (M : D.Weight) (split : BinaryPairingStatement.{g,r,i,o})
    (hd : B.C.dim (q.gl j) = 1) (good : B.C.goodType (B.P D.z).group (q.gl j))
    (packet : D.SplitPacket) {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {F : MixedHead.Family B D.base q.residual} {U : MixedHead.Family B D.z y}
    (reorder : ∀ i, Reordering R q (F.standard i) ((B.group D.z).binaryInduced M.χ)
      (B.packet D.z).label U.standard) (i : (B.packet D.base).Occ) (c : q.Class)
    (hc : c.val = F.quotient i) :
    ∃ f : ∀ b, (U.standard b).rep.representation.IntertwiningMap (R.ind q c),
      ∀ y, ∃ x : ∀ b, (U.standard b).rep, ∑ b, f b (x b) = y := by
  have dbl := D.doubleBlock hd good
  obtain ⟨⟨_,signed⟩,_⟩ := (split _ dbl _ M.index M.χ M.smooth M.invariant).2
    (B.packet D.z) ⟨packet.free,M.pairing,M.line⟩
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (B.P D.z).I by rw [dbl.1]; decide)
  obtain ⟨S,_⟩ := (signed b).2
  exact packet_surjection_of_reordering (F := F) (V := U) S reorder i c hc

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}

/-- In dimension one swapping the two tensor factors fixes the GL block
itself. Transport good type down the two residual ranks. -/
theorem InnerKeys.goodLine {j : Fin P.q.t} (E : InnerKeys P.q j) (range : StandardRange B)
    (hd : B.C.dim (P.q.gl j) = 1) (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    B.C.goodType (B.P E.z).group (P.q.gl j) := by
  have hb : c.X.D.factors.b = 1 := Subtype.ext (length_one P j hd)
  have block : P.q.gl j = c.pres.gl c.T.j := by
    rw [P.gl', ← names.gl, names.swap _ (.inl rfl), hb]
  have chg : RankChange P.y.G P.q.residual.G := ⟨P.q.same,_,P.q.balance⟩
  have chg' : RankChange c.key.G P.y.G := by rw [P.group]; exact P.change
  rw [block]
  exact (range.sign _ _ E.restore.residual _).mpr ((range.sign _ _ E.change _).mp
    ((range.sign _ _ chg _).mp ((range.sign _ _ chg' _).mp good)))

end Langlands.Endoscopy.CoTempered.MixedPlane
