import Langlands.Endoscopy.Weighted.TruncatedFace
import Langlands.Endoscopy.Weighted.TwistedClassMass
import Langlands.Endoscopy.Weighted.LeviBlock

/-! # The coarse character count for a measured Levi block -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory

universe u v w x y
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E}

namespace HeightBlock

/-- Measurability in each class of the density and each individual height. -/
def MeasurableData [MeasurableSpace E] (B : HeightBlock.{u,v,w} a) : Prop :=
  (∀ c, Measurable (B.f c)) ∧ ∀ c S, Measurable fun t => B.H c t S

theorem MeasurableData.product [MeasurableSpace E] [BorelSpace E]
    {B : HeightBlock.{u,v,w} a} {C : HeightBlock.{u,x,y} a} (hB : B.MeasurableData)
    (hC : C.MeasurableData) : (B.product C).MeasurableData :=
  ⟨fun c => ((hB.1 c.1).comp measurable_fst).mul ((hC.1 c.2).comp measurable_snd),
   fun c S => ((hB.2 c.1 S).comp measurable_fst).add ((hC.2 c.2 S).comp measurable_snd)⟩

variable (B : HeightBlock.{u,v,w} a) (R : Finset E) (L : Submodule ℝ E) (Q : Finset E)
  (Γ : Type*) [AddGroup Γ] [AddAction Γ ↥(a ⊓ Lᗮ)] {S : Type*} [AddCommGroup S]

/-- Remove the character already in the class density and restore the common
centralizer and discriminant factors before forming twisted fixed point sums. -/
def truncatedMass (i : B.C → S) (χ : AddChar S ℂ) (b : ℂ) (q r : ℕ)
    (c : B.C) (ξ : ↥(a ⊓ Lᗮ)) : ℂ :=
  χ (-i c) * (b * (q : ℂ) ^ r * B.truncatedFace R L Q Γ c ξ)

variable {B R L Q Γ} [MeasurableSpace E] [BorelSpace E]
  [Countable Γ] [MeasurableConstVAdd Γ ↥(a ⊓ Lᗮ)] [VAddInvariantMeasure Γ ↥(a ⊓ Lᗮ) volume]
  {D : Set ↥(a ⊓ Lᗮ)} {i : B.C → S} {χ : AddChar S ℂ} {b z : ℂ} {n q r : ℕ}

/-- Fourier projection of the generic truncated spectra recovers the volume-weighted
face integral with the symmetry index and the covolume in the denominator. -/
theorem count_of_truncated [Fintype S] (hB : B.Admissible R) (hm : B.MeasurableData)
    (hQ : Q ∈ faces R a) (he : faceSpace R a Q = L)
    (hD : IsAddFundamentalDomain Γ D volume) (hv : volume.real D ≠ 0) (hn : Nat.card S = n)
    (h : ∀ᵐ ξ ∂volume.restrict D, ClassSpectrum i
      (fun c => B.truncatedMass R L Q Γ i χ b q r c ξ) χ z) :
    z = (b / (volume.real D : ℂ)) * (q : ℂ) ^ r / n * B.faceValue R L Q := by
  have hh (c : B.C) := by
    have := hB.sfinite c
    have hi := hB.integrable Q hQ c
    rw [he] at hi
    exact B.integral_truncatedFace hD c (hm.2 c) (hm.1 c) hi
  have hf (c : B.C) : Integrable (B.truncatedMass R L Q Γ i χ b q r c) (volume.restrict D) :=
    ((hh c).1.const_mul _).const_mul _
  rw [← measureReal_restrict_apply_univ D]
  refine ClassSpectrum.count (by rwa [measureReal_restrict_apply_univ]) hn hf h ?_
  unfold faceValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [truncatedMass, integral_const_mul, (hh c).2]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

end HeightBlock

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι E}
  {T : LeviRootRow G ⊤} {B : LeviBlock.{u,v,w} T} {N : ι} {Q : Finset E}
  [MeasurableSpace E] [BorelSpace E] {Γ : Type*} [AddGroup Γ] [Countable Γ]
  [AddAction Γ ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)] [MeasurableConstVAdd Γ ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)]
  [VAddInvariantMeasure Γ ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ) volume]
  {D : Set ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)} {S : Type*} [AddCommGroup S] [Fintype S]
  {i : B.block.C → S} {χ : AddChar S ℂ} {b z : ℂ} {n q r : ℕ}

/-- Any face over the chosen Levi can be used for the truncated count. -/
theorem count_of_truncated (hm : B.block.MeasurableData)
    (hQ : Q ∈ faces T.R (G.flat ⊥)) (he : faceSpace T.R (G.flat ⊥) Q = G.flat N)
    (hD : IsAddFundamentalDomain Γ D volume) (hv : volume.real D ≠ 0) (hn : Nat.card S = n)
    (h : ∀ᵐ ξ ∂volume.restrict D, ClassSpectrum i
      (fun c => B.block.truncatedMass T.R (G.flat N) Q Γ i χ b q r c ξ) χ z) :
    z = (b / (volume.real D : ℂ)) * (q : ℂ) ^ r / n * B.value N := by
  rw [← B.descends N le_top Q hQ he]
  exact B.block.count_of_truncated B.admissible hm hQ he hD hv hn h

end LeviBlock
end Langlands.Endoscopy.Weighted
