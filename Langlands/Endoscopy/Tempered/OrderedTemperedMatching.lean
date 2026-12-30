import Langlands.Endoscopy.Tempered.OrderedTemperedMatchingStatement
import Langlands.Endoscopy.Tempered.ResidualActionProof
import Langlands.Endoscopy.CoTempered.OrderedResidualProof
import Langlands.Endoscopy.CoTempered.LeviCyclesProof
import Langlands.Endoscopy.Classification.ResidualDeterminant
import Langlands.Endoscopy.Classification.SignedActionApplicationProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers
open Parameter Parameter.LocalKind MeasureTheory
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical

universe u t v k i g r o a l f b d m n

namespace OrderedTempered
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)

include A in
private theorem central (x : Key K) (hx : B.C.kind (B.P x).group = .evenO) :
    (B.P x).family.det (Packet.z _) = 0 := by
  have hd (b : B.C.Block) : B.C.dim (B.C.dualConj b) = B.C.dim b := by
    have h := A.C.dual b 1 1 1
    have he : blockAction A.P.lift 1 = 1 := by
      cases A.P.lift <;> simp [blockAction]
    rw [he, inv_one, inv_one] at h
    change Matrix.trace ((A.C.rep (B.C.dualConj b)).val 1).val =
      Matrix.trace ((A.C.rep b).val 1).val at h
    simpa using h
  rw [B.central_det_degree x hd]
  rw [B.kind, B.group_eq] at hx
  generalize x.G = G at hx ⊢
  cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, reduceCtorEq]

include A in
private theorem component (I : OrderedSwap.Reflections B) (y : Key K)
    (hr : (B.group y).haar.Regular)
    (hf : ∀ h : OrderedSwap.Outer B y, (B.packet y).MultiplicityFree ∧
      OrderedSwap.Fibers.{t,v,k,i,g,r,o,m,n} I y h)
    (hy : y.G ≠ Index.splitEven 0) (s : Packet.A (B.P y).I) :
    ResidualComponent B y s (OrderedSwap.shift I y s) := by
  by_cases h : OrderedSwap.Outer B y
  · obtain ⟨hm,hb,J,inst,L,hi,hs,he⟩ := hf h
    let E := I y h
    have hc (z) : (E.character z : ℂ) = if z ∈ (B.group y).identity then 1 else -1 := by
      split
      · next hz => rw [E.character_of_mem hz, Units.val_one]
      · next hz => rw [E.character_of_not_mem hz, Units.val_neg, Units.val_one]
    obtain ⟨hind,ht,htw,_⟩ := residualAction B y h.1 (central A y h.1) hr hm hb L
      E.character hi hc hs he
    exact .inr ⟨h.1,hind,ht,htw,E.character,E.ε,hc,E.not_mem,(pow_two _).trans E.mul_self,
      dite_eq_left h⟩
  · exact .inl ⟨fun hk => h ⟨hk,hy⟩, dite_eq_right h⟩

end OrderedTempered

set_option maxHeartbeats 3000000 in
/-- The same descended GL twists give all residual and reflection matches. -/
theorem orderedTemperedMatching :
    OrderedTemperedMatchingStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n} := by
  intro hi hl V _ _ K B D Λ S A I R x q C y hq hx ht hy lower
  have temp : y.G.Tempered y.ψ := by
    have h := hx.2.mp ht
    rw [q.blocks] at h
    apply hy.2.mpr
    intro b hb
    exact h b (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
  obtain ⟨he,hf⟩ := lower y rfl (q.proper hq).smaller temp
  let := C.F.countRes
  have hr : (B.group y).haar.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have comp := OrderedTempered.component A I y hr hf
  have ord (s) := orderedResidual hi hl (C.Y s) (C.geometry s) (he s)
  refine ⟨OrderedTempered.central A x, ?_, ?_, ?_⟩
  · intro h
    have h0 : OrderedSwap.shift I y 0 = 1 := by
      unfold OrderedSwap.shift
      split
      · exact ite_eq_left (zero_mem _)
      · rfl
    exact h0 ▸ comp h 0
  · exact fun s => ⟨fun h => comp h s, fun h => dite_eq_right (fun ho => ho.2 h), (ord s).1⟩
  obtain ⟨U,hU⟩ := R.linear.exists_twists q C.θ C.T
  have lifts : R.SignedLifts q U := by
    intro w m
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hU.1]
    exact C.lift w m
  have inv : ∀ j, Function.Involutive (U.θ (q.gl j)) := by
    rw [hU.1]
    exact C.involution
  refine ⟨U,hU,lifts,inv,fun w s => ?_⟩
  obtain ⟨O⟩ := C.orbit U hU w s
  let H := (ord s).2
  let P : LeviCycles.Residual D y s := ⟨(C.Y s).groupOrbits.Regular,
    OrderedResidual.source _, OrderedResidual.target _, H.component, H.transfer⟩
  have M : LeviCycles.Formula C.F U w s (OrderedSwap.shift I y s) :=
    ⟨O.T, P, O.Ξ, O.Λ, O.left, O.right, O.source, O.target, O.normalization⟩
  exact M.matched lifts inv

end Langlands.Endoscopy.Tempered
