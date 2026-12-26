import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamily
import Langlands.Endoscopy.CoTempered.MixedHeadProof
import Langlands.Endoscopy.CoTempered.MixedPairingProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Endoscopy.CoTempered.MixedTailFamilyProof
import Langlands.Endoscopy.CoTempered.MixedCharacterFamilyProof
import Langlands.Endoscopy.CoTempered.MixedStringFamilyProof

/-! # Selecting the inducing occurrence by the mixed standard quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MixedReplacement MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h

/-- A label of multiplicity one has a nonempty fiber of occurrences. -/
private theorem fiber_of_once {A : Type u} {G : Type g} [AddCommGroup G]
    {P : PairedPacket.{u,g,o} A G} {a : A} (h : P.multiplicity a = 1) :
    Nonempty (P.Fiber a) :=
  Fintype.card_pos_iff.mp (show 0 < Fintype.card (P.Fiber a) from Nat.zero_lt_one.trans_le h.ge)

/-- The ascending derivatives of `StarChain.ascendTail` stay in a scope
`MixedTail.Scope`: each step is a derivative at a length `C.d + 2 + 2k ≥ 2`,
under which the scope is closed. -/
private theorem scope_ascent {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)}
    {p : W → ℕ → ℂ} (C : StarChain φ p) {X : JacquetSpectrum.{w,v,a} W}
    (A : MixedTail.Scope X) {π τ : X.Rep} (hp : A.mem π)
    (ht : C.ascendTail X.system π = some τ) : A.mem τ := by
  unfold StarChain.ascendTail at ht
  split at ht
  · exact Option.some.inj ht ▸ hp
  · generalize (C.t - (C.d + 2)) / 2 = k at ht
    induction k generalizing τ with
    | zero => exact A.closed _ _ C.ρ (C.d+2) hp (by omega) ht
    | succ k ih =>
      change (X.system.ascend C.ρ (C.d+2) π k).bind
        (X.system.deriv C.ρ (C.d+2+2*(k+1))) = some τ at ht
      obtain ⟨ξ,hξ,h⟩ := Option.bind_eq_some_iff.mp ht
      exact A.closed _ _ C.ρ (C.d+2+2*(k+1)) (ih hξ) (by omega) h

set_option maxHeartbeats 1500000 in
theorem mixedComponentSelectFamily : MixedComponentSelectFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h} := by
  intro V grp top K B J Λ S R W inst ok c C hc dual hρ hg x y z d I td pd py iy ey px ix ex
  let Z := I.T.spectrum
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue I.swap.occ b e := by
    intro b e he
    exact (I.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen I.T.L I.swap.occ b e) I.swap.param.symm)
  obtain ⟨rule,_⟩ := mixedTailFamily Z C I.swap.occ I.L I.base criterion I.swap.param
  obtain ⟨hfull,π,μ,hπ,hμ,hparam,hgen⟩ := mixedCharacterFamily C dual (c.X.block,c.X.D.factors.b) hρ hg
    Z.system I.swap.occ I.base.even (fun _ h => c.blocks.length_pos h) I.swap.param values criterion rule hc
  have hmem := scope_ascent C I.base.scope hπ.choose_spec.2.choose hμ
  obtain ⟨j,rfl⟩ := I.fiber μ hmem hparam
  obtain ⟨once,k',hk,hpair⟩ := (mixedHead J z y d _ I.F I.Q td pd iy ey).2 j
  have once' := ((mixedPairing J y x I.P py px ix ex).1 (I.F.quotient j)).trans once
  obtain ⟨⟨occ,ho⟩⟩ := fiber_of_once once'
  let u : TableIrr B := ⟨(B.P y).group,I.F.quotient j⟩
  have hoc : I.L (atom (TableOcc.code (I.E.occ j))) u ≠ 0 :=
    I.factors j _ (by rw [I.F.once]; exact one_ne_zero)
  have hout : ∀ ξ : TableOcc B, TableOcc.code ξ ≠ u := by
    intro ξ he
    have ht : MixedTable.temp u := he ▸ I.tempered ξ (.inl (congrArg Sigma.fst he))
    exact I.F.positive j ht
  obtain ⟨hp,hn⟩ := mixedStringFamily Z C I.swap.occ I.L I.base I.higher criterion I.swap.param hc hfull
    π _ hπ hμ u hoc hout
  refine ⟨⟨j,k',occ,hparam,hk,ho,once,by rw [ho]; exact once',hpair,?_,?_,hp,?_⟩⟩
  · intro b
    rw [hpair,I.old]
    have he : TableOcc.gen I.T.L (I.E.occ j) (I.T.L.label z b).1 (I.T.L.label z b).2 =
        B.sign z j (e b) := by
      apply TableOcc.gen_of_label
      intro k k' eq
      exact congrArg (fun s => (B.packet z).pairing j s) ((B.P z).family.gen_eq (I.E.reads k k' eq))
    exact he.symm.trans (hgen _ _ ((TableOcc.mem_param I.T.L).mpr ⟨b,rfl⟩))
  · rw [hpair,I.drop]
    simp [PacketTable.sign,AddChar.map_zero_eq_one]
  · have hsource : I.run.U.symm (TableOcc.code I.swap.occ) = c.inducingClass := by
      unfold StarPacketCase.inducingClass
      rw [← c.mark.inducing]
      exact JacquetHead.preimage I.source I.swap.assigned c.T.inducingOcc
    have h := hn I.run.N I.run.U (fun e he _ _ => I.run.commute e (le_trans C.hd he))
    change JacquetWord.applyWord _ _ _ _ (atom (I.run.U.symm (TableOcc.code I.swap.occ))) =
      Finsupp.single (I.run.U.symm ⟨(B.P y).group,I.F.quotient j⟩) _ at h
    rw [hsource,I.inverse,← ho] at h
    exact h

end Langlands.Endoscopy.CoTempered
