import Langlands.Endoscopy.Weighted.DecomposedMeasurability
import Langlands.Endoscopy.Weighted.LeviPerverseComparison

/-! # Generic truncations and the comparison on an open set -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviBlock
open GMFamily MeasureTheory Langlands.Henniart.Laumon
open scoped Classical
universe u v w x
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι E}
  {T : LeviRootRow G ⊤} (B : LeviBlock.{u,v,w} T) (N : ι)

/-- A face over the chosen Levi, a lattice with a fundamental domain in the face
space, and a finite group of invariants for the classes of the measured block. -/
structure TruncationData where
  P : parabolics T.R (G.flat ⊥)
  Q : Finset E
  face : Q ∈ faces T.R (G.flat ⊥)
  space : faceSpace T.R (G.flat ⊥) Q = G.flat N
  Γ : AddSubgroup ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)
  [countable : Countable Γ]
  D : Set ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)
  fundamental : IsAddFundamentalDomain Γ D volume
  covolume : volume.real D ≠ 0
  S : Type v
  [group : AddCommGroup S]
  [finite : Fintype S]
  i : B.block.C → S
  χ : AddChar S ℂ

namespace TruncationData
attribute [instance] countable group finite
variable {B N} (A : B.TruncationData N)

/-- The Fourier equations for a fixed truncation, with heights based at `P`. -/
def Spectrum (b : ℂ) (q r : ℕ) (ξ : ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)) (z : ℂ) : Prop :=
  ClassSpectrum A.i (fun c => (B.based A.P).block.truncatedMass T.R (G.flat N) A.Q A.Γ
    A.i A.χ b q r c ξ) A.χ z

theorem count (hm : B.MeasurableDifferences) {b z : ℂ} {n q r : ℕ} (hn : Nat.card A.S = n)
    (h : ∀ᵐ ξ ∂volume.restrict A.D, A.Spectrum b q r ξ z) :
    z = b / (volume.real A.D : ℂ) * (q : ℂ) ^ r / n * B.value N :=
  (B.based A.P).count_of_truncated (HeightBlock.MeasurableDifferences.based A.P hm)
    A.face A.space A.fundamental A.covolume hn h
end TruncationData

/-- The coarse coefficient can vary with the truncation. Only the condition `H`
on it and the normalization data are fixed throughout the domain. -/
def GenericSpectrum (c : ℂ) (q r n : ℕ) (H : ℂ → Prop) : Prop :=
  ∃ (A : B.TruncationData N) (b : ℂ), b / (volume.real A.D : ℂ) = c ∧ Nat.card A.S = n ∧
    ∀ᵐ ξ ∂volume.restrict A.D, ∃ z, A.Spectrum b q r ξ z ∧ H z

namespace GenericSpectrum
variable {B N} {c : ℂ} {q r n : ℕ}

theorem count {H : ℂ → Prop} {z : ℂ} (h : B.GenericSpectrum N c q r n H)
    (hm : B.MeasurableDifferences) (hz : ∀ y, H y → y = z) :
    z = c * (q : ℂ) ^ r / n * B.value N := by
  obtain ⟨A, b, rfl, hn, h⟩ := h
  apply A.count hm hn
  filter_upwards [h] with ξ hξ
  obtain ⟨y, hy, ht⟩ := hξ
  exact hz y ht ▸ hy

/-- Comparison with a fixed family of fine traces forces the generic coefficient
to be constant, so that one can average the Fourier equations. -/
theorem of_open {k : Type x} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {φ : PadicAlgCl ℓ →+* ℂ} {J : Type*} [Fintype J]
    {e : J → ℕ} {fine : J → ℂ} (h : B.GenericSpectrum N c (Nat.card k) r n
      (fun z => WeilTrace.OpenRealization k ℓ φ z e fine)) (hm : B.MeasurableDifferences) :
    c * (Nat.card k : ℂ) ^ r / n * B.value N = ∑ j, (Nat.card k : ℂ) ^ e j * fine j :=
  (h.count hm fun _ hy => hy.eq_sum).symm

end GenericSpectrum
end Langlands.Endoscopy.Weighted.LeviBlock
