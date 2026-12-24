import Langlands.Endoscopy.Classification.NormalizerGroup
import Langlands.Endoscopy.Packet.CoTempered
import Langlands.Endoscopy.Classical.TitsEvenAction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits
open scoped Classical

universe u v w i g r o a f l

/-- One reflected block of width `n`, with no residual flip. In a turned
wing the chart changes by the last-axis reflection on both sides. -/
def OneReflectedBlock {m : ℕ} (n : ℕ) (s : Signed (m + 1)) : Prop :=
  ∃ k : ℕ, (k = m ∨ k = m + 1) ∧ ∃ (c : EvenOrthogonal.Cuts k) (C : BlockMap c c)
    (h : ↥c.ends), c.width h = n ∧ C.sign = Pi.single h 1 ∧
    (Even.Corresponds C 0 s ∨
      Even.Corresponds C 0 ((swapLast (m+1)).comp (s.comp (swapLast (m+1)))))

/-- At a good reflection the determinant on the packet quotient reads the
width of the flipped GL block. In full even orthogonal coordinates the
normalizer representative has precisely this character. -/
def ReflectionSignStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (q : B.Presentation x)
    (hz : (B.P x).family.det (z _) = 0) (j : Fin q.t),
    B.C.goodType (B.P x).group (q.gl j) →
    let δ := parityCharacter ((B.P x).family.evenDet hz (q.componentHom (q.reflGen j)).toAdd)
    δ = (-1 : ℂ) ^ B.C.dim (q.gl j) ∧
    ∀ {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)
      (χ : (B.group x).X →* ℂˣ),
      (∀ t, (χ t : ℂ) = if t ∈ (B.group x).identity then 1 else -1) →
      ∀ {F : Type f} [Field F] [CharZero F] {L : Type l} [Field L] [CharZero L] [Algebra F L]
        {m : ℕ} {d : Fˣ} {b : L} (hb : b ^ 2 = algebraMap F L d)
        (e : (B.group x).X ≃* Even.fullPoints m d),
        (∀ t, t ∈ (B.group x).identity ↔ e t ∈ Even.special m d) →
        ∀ (s : Signed (m + 1)), OneReflectedBlock (B.C.dim (q.gl j)) s →
          ∀ y : (B.group x).X, y ∈ (B.group x).identity →
            let g := (R.lift q (q.reflGen j).2).rep
            ((Even.fullFrame m d b hb).read (e (y * g)) = matrix .even L s ∨
              (Even.fullFrame m d b hb).read (e (y * g⁻¹)) = matrix .even L s) →
            (χ g : ℂ) = δ

end Langlands.Endoscopy.Tempered
