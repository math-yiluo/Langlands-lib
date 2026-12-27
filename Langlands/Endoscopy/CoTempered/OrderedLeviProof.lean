import Langlands.Endoscopy.CoTempered.OrderedLevi
import Langlands.Endoscopy.CoTempered.OrderedResidualProof
import Langlands.Endoscopy.CoTempered.LeviEndpointProof
import Langlands.Endoscopy.CoTempered.SwapDeterminantProof

/-! # From ordered residual orbits to the paired Levi identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MeasureTheory Tempered
open scoped Classical
universe u t v k i g r o a l f b d z j

namespace OrderedLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {x : Key K}
    {ε : A (B.P x).I → (B.group x).X}

private theorem simple (h : Row.{t,v,k,i,g,r,o,z,j} B x ε) :
    (B.packet x).MultiplicityFree := by
  rcases h.2 with ⟨_, hm, _⟩ | ⟨_, X, M, ha, hm, _⟩
  · exact hm
  have old := X.swap.old_simple hm
  obtain ⟨e, he, _⟩ := ha
  intro b b' hb
  obtain ⟨q, rfl⟩ := e.surjective b
  obtain ⟨q', rfl⟩ := e.surjective b'
  rw [he, he] at hb
  exact congrArg e (old ((B.duality M).injective _ (show
    (B.duality M).dual _ (X.swap.old.label q) = (B.duality M).dual _ (X.swap.old.label q') from hb)))

private theorem component (h : Row.{t,v,k,i,g,r,o,z,j} B x ε)
    (hx : x.G ≠ Index.splitEven 0) (hr : (B.group x).haar.Regular)
    (s : A (B.P x).I) : ResidualComponent B x s (ε s) := by
  by_cases ho : B.C.kind (B.P x).group = .evenO
  · rcases h.2 with ⟨_, _, ht⟩ | ⟨_, X, M, ha, _, hc⟩
    · obtain ⟨I, t, act, he⟩ := ht ⟨ho,hx⟩
      obtain ⟨hi, hc, _⟩ := residualSpectrum B x hr
      refine Or.inr ⟨ho, hi, hc, ⟨t, act⟩, I.character, I.ε, ?_, I.not_mem,
        (pow_two _).trans I.mul_self, he s⟩
      intro q
      split
      · next hz => rw [I.character_of_mem hz, Units.val_one]
      · next hz => rw [I.character_of_not_mem hz, Units.val_neg, Units.val_one]
    · obtain ⟨hb, T, he⟩ := hc ⟨ho,hx⟩
      rw [he s]
      exact (swapDeterminant X M ha hb ho hr T).2 s
  · exact Or.inl ⟨ho, h.1 (fun h' => ho h'.1) s⟩

end OrderedLevi

set_option maxHeartbeats 3000000 in
/-- The ordered transfer supplies the same residual distributions for every descent. -/
theorem orderedLevi : OrderedLeviStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z,j} := by
  intro hi hl V _ _ K B D Λ S A R x p hB he ha C
  have H := fun s => orderedResidual hi hl (C.Y s) (C.geometry s) (he s)
  refine ⟨⟨ha, C.θ, C.T, C.F, C.involution, C.lift, ?_⟩, fun s => (H s).1⟩
  intro U hu w s
  have hs : R.SignedLifts p U := by
    intro w m
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hu.1]
    exact C.lift w m
  have hθ : ∀ j, Function.Involutive (U.θ (p.gl j)) := by
    rw [hu.1]
    exact C.involution
  obtain ⟨O⟩ := C.orbit U hu w s
  have hr := (H s).2
  let P : LeviCycles.Residual D p.residual s := ⟨(C.Y s).groupOrbits.Regular,
    OrderedResidual.source _, OrderedResidual.target _, hr.component, hr.transfer⟩
  have hf : LeviCycles.Formula C.F U w s (C.ε s) :=
    ⟨O.T, P, O.Ξ, O.Λ, O.left, O.right, O.source, O.target, O.normalization⟩
  by_cases hx : p.residual.G = Index.splitEven 0
  · rw [C.row.1 (fun h => h.2 hx) s] at hf
    exact ((leviEndpoint C.F U hB hx).2.2 w s).2.2.2 hs hθ hf
  · let := C.F.countRes
    have reg : (B.group p.residual).haar.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have hm := OrderedLevi.simple C.row
    exact leviCycles C.F U hs hθ he (fun _ _ h => congrArg _ (hm h)) w s _
      (OrderedLevi.component C.row hx reg s) hf

end Langlands.Endoscopy.CoTempered
