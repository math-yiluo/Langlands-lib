import Langlands.Endoscopy.Tempered.ReflectionSignStatement
import Langlands.Endoscopy.Classical.TitsEvenActionRelative
import Langlands.Endoscopy.Classical.TitsEvenActionMatrix

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits
open scoped Classical

universe u v w i g r o a f l

namespace ReflectionSign

private theorem width_parity {m n : ℕ} {s : Signed (m + 1)}
    (hs : OneReflectedBlock n s) : (s.flips.card : ZMod 2) = n := by
  obtain ⟨k, hk, c, C, h, hn, hsg, hc⟩ := hs
  have hw : C.parity = (n : ZMod 2) := by simp [BlockMap.parity, hsg, Pi.single_apply, hn]
  have hp : ∀ t : Signed (m+1), Even.Corresponds C 0 t → (t.flips.card : ZMod 2) = n := by
    intro t ht
    rcases hk with rfl | rfl
    · rw [Even.Chart.block_parity ht, hw, add_zero]
    · rw [Even.Chart.parity_succ ht, hw, add_zero]
  rcases hc with h | h
  · exact hp _ h
  · have he := hp _ h
    rw [flips_comp_parity, flips_comp_parity, add_left_comm,
      CharTwo.add_self_eq_zero, add_zero] at he
    exact he

private theorem in_special {F : Type f} [Field F] [CharZero F]
    {L : Type l} [Field L] [CharZero L] [Algebra F L] {m : ℕ} {d : Fˣ} {b : L}
    (hb : b ^ 2 = algebraMap F L d) (x : Even.fullPoints m d) (s : Signed (m+1))
    (h : (Even.fullFrame m d b hb).read x = matrix .even L s) :
    x ∈ Even.special m d ↔ (s.flips.card : ZMod 2) = 0 := by
  let U := Even.splitting m d b hb
  let X := Matrix.GeneralLinearGroup.map (algebraMap F L) x.val
  have he : U⁻¹ * X * U = Even.Chart.N L s := by
    apply Units.ext
    exact h.trans (Even.Chart.mono_val (F := L) s).symm
  rw [mul_assoc] at he
  have hu : X * U = U * Even.Chart.N L s := by rw [← he, mul_inv_cancel_left]
  obtain ⟨y, hy, _, hmem⟩ := Even.Chart.mem_of_read hb hu
  rwa [show y = x from Subtype.ext hy] at hmem

end ReflectionSign

theorem reflectionSign : ReflectionSignStatement.{u,v,w,i,g,r,o,a,f,l} := by
  intro W _ _ K B x q hz j hj δ
  have hδ : δ = parityCharacter (B.C.dim (q.gl j) : ZMod 2) := by
    dsimp only [δ]
    rw [q.componentHom_refl_good j hj]
    let k := q.places (.inr (⟨j, hj⟩, false))
    change parityCharacter ((B.P x).family.det (Packet.e k)) = _
    have hdim : (B.P x).family.dim k = B.C.dim (q.gl j) := by
      change B.C.dim ((B.P x).block k) = _
      rw [show (B.P x).block k = q.gl j from q.inserts ⟨j,hj⟩ false]
    simp [GoodFamily.det, dimParity, Packet.e, hdim]
  refine ⟨hδ.trans (parityCharacter_natCast _), ?_⟩
  intro D R χ hχ F _ _ L _ _ _ m d b hb e he s hs y hy g hread
  have hmem : g ∈ (B.group x).identity ↔ (s.flips.card : ZMod 2) = 0 := by
    have cancel : ∀ t, y * t ∈ (B.group x).identity ↔ t ∈ (B.group x).identity :=
      fun _ => (B.group x).identity.mul_mem_cancel_left hy
    rcases hread with h | h
    · rw [← ReflectionSign.in_special hb _ _ h, ← he, cancel]
    · rw [← ReflectionSign.in_special hb _ _ h, ← he, cancel, inv_mem_iff]
  rw [hχ, hmem, ReflectionSign.width_parity hs, hδ]
  by_cases h : (B.C.dim (q.gl j) : ZMod 2) = 0 <;> simp [parityCharacter, h]

end Langlands.Endoscopy.Tempered
