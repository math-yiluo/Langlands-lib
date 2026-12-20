import Langlands.Endoscopy.Outer.PacketDetectionStatement
import Langlands.Endoscopy.Outer.WhittakerTraceProof

/-! # Packet detection on a single matching tensor -/

namespace Langlands.Endoscopy.Outer
open ECR Tempered

universe u v w i g r o

/-- A single contributing occurrence gives connected value one on a
symplectic factor with vanishing Arthur element. -/
private theorem connectedValue_of_single {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : Parameter.{u,v,w,i} C} (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (f : S.ConnectedTest P.group) (b : packet.Occ → ℂ)
    (hk : C.kind P.group = .symplectic) (ha : P.sArthur = 0) (hb : Single b)
    (hθ : ∀ j, S.theta P.group (packet.label j) f.val = b j) :
    S.connectedValue P packet f = 1 := by
  obtain ⟨j, hj, hrest⟩ := hb
  simp only [Spectrum.connectedValue, Spectrum.distribution, hk, Kind.index, Nat.cast_one,
    inv_one, ha, zero_add, map_zero, AddChar.map_zero_eq_one, one_mul, hθ]
  rw [Finset.sum_eq_single j]
  · exact hj
  · exact fun k _ hkj => hrest k hkj
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- Evaluate both connected factors, identify the full traces with the action
on Whittaker functionals, and use the matching tensor once for detection. -/
theorem packetDetection : PacketDetectionStatement := by
  intro W _ _ K B x D s ε U χ h J π b c f y hε hdim hk₁ hk₂ ha₁ ha₂ hb hc hs hm hπ h₁ h₂
  have hvalue : (D.E x s).value y = 1 := by
    rw [Endoscopic.value,
      connectedValue_of_single (D.E x s).posPacket y.1 b hk₁ ha₁ hb h₁,
      connectedValue_of_single (D.E x s).negPacket y.2 c hk₂ ha₂ hc h₂, one_mul]
  have hacts (j : J) : ActsBy ε U χ ((B.group x).model (π j)).representation
      (B.S.theta (B.P x).group (π j) f) :=
    ((whittakerTraceCriterion h _ hε (hdim j)).1 _).mpr (hπ j)
  refine ⟨hvalue, hacts, fun hcover => ?_⟩
  refine ⟨1, fun _ => 1, fun _ => f, fun _ => y, fun _ => ⟨hs, hm⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_one, one_mul, hvalue]
  · intro i
    obtain ⟨j, hj⟩ := hcover i
    have hi := hacts j
    rw [hj] at hi
    simpa only [Fin.sum_univ_one, one_mul, ActsBy] using hi

end Langlands.Endoscopy.Outer
