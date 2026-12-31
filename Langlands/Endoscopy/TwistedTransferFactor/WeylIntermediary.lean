import Langlands.Endoscopy.TwistedTransferFactor.Intermediary
import Langlands.Endoscopy.TwistedTransferFactor.SourceParameter
import Langlands.Endoscopy.TransferFactor.ChiEmbedding

/-! # Lifts to the intermediary from the Galois–Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter TransferFactor CentreLattice SourceTorus
universe u v

namespace Intermediary

variable {W : Type u} [Group W] {n : ℕ} (E : Subgroup (ComplexGL n × W))

/-- The projection to the Weil coordinate. -/
abbrev projection : E →* W := (MonoidHom.snd _ _).comp E.subtype

/-- The inclusion in the extension of a matrix torus in the kernel. -/
def torusMap {Y : Type v} [AddCommGroup Y] (j : Points Y →* ComplexGL n)
    (h : ∀ t, (j t, (1 : W)) ∈ E) : Points Y →* E :=
  ((MonoidHom.inl _ W).comp j).codRestrict E h

end Intermediary

open Intermediary

/-- The section times a Weyl correction gives lifts realizing the torus action.
The included torus is its own centralizer inside the kernel. -/
def WeylIntermediaryStatement : Prop :=
  ∀ {W : Type u} [Group W] {Γ : Type v} [Group Γ] {n : ℕ} (E : Subgroup (ComplexGL n × W))
    {I X Y : Type v} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing I ℤ X Y} {b : P.Base}
    {j : Points Y →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}
    (h : IsDualSplitting E P b j x s) (q : W →* Γ) (ρ : Representation ℤ Γ Y),
    (∀ w, ∃ ω m, IsGaloisWeylTwist E P b ρ q j x s w ω m) →
    let i := torusMap E j h.torus_mem
    Function.Injective i ∧ (∀ t, projection E (i t) = 1) ∧
    (∀ g, projection E g = 1 → (∀ t, g * i t = i t * g) → g ∈ i.range) ∧
    Realizable (projection E) i (onDual q ρ) ∧
    ∀ w ω m, IsGaloisWeylTwist E P b ρ q j x s w ω m →
      (m * s w, w) ∈ E ∧ ∀ t, m * s w * j t * (m * s w)⁻¹ = j (dualAct q ρ w t)

end Langlands.Endoscopy.TwistedTransferFactor
