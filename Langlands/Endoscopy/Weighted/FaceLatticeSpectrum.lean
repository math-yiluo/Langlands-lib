import Langlands.Endoscopy.Weighted.ProjectedHeightLattice
import Langlands.Endoscopy.Weighted.IntegralPlaceProducts

/-! # Generic Fourier equations on the cocharacter lattice of a face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory Nonstandard
open scoped Classical
universe u v w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeviBlock
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι E}
  {T : LeviRootRow G ⊤} (B : LeviBlock.{u,v,w} T) (N : ι)
  (Λ : Submodule ℤ ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ))

/-- Fourier comparison for the original heights, at almost every point in the
relative space. The scale `b` is the coefficient before covolume normalization. -/
def LatticeSpectrum (c : ℂ) (q r n : ℕ) (H : ℂ → Prop) : Prop :=
  ∃ Q ∈ faces T.R (G.flat ⊥), faceSpace T.R (G.flat ⊥) Q = G.flat N ∧
    ∃ (S : Type v) (_ : AddCommGroup S) (_ : Fintype S) (i : B.block.C → S)
      (χ : AddChar S ℂ) (b : ℂ), b / (ZLattice.covolume Λ volume : ℂ) = c ∧ Nat.card S = n ∧
        ∀ᵐ ξ ∂volume, ∃ z, ClassSpectrum i
          (fun u => B.block.truncatedMass T.R (G.flat N) Q Λ.toAddSubgroup i χ b q r u ξ) χ z ∧ H z

variable {B N Λ} {c : ℂ} {q r n : ℕ} {H : ℂ → Prop}

theorem GenericSpectrum.of_lattice (hΛ : HasLatticeBasis Λ)
    (hB : ∀ P : parabolics T.R (G.flat ⊥), B.block.IntegralBase P (G.flat N) Λ.toAddSubgroup)
    (h : B.LatticeSpectrum N Λ c q r n H) : B.GenericSpectrum N c q r n H := by
  obtain ⟨Q, hQ, hspace, S, g, f, i, χ, b, hb, hn, hs⟩ := h
  obtain ⟨p, hp, -⟩ := mem_faces_iff.mp hQ
  obtain ⟨P, hP, -⟩ := exists_parabolic_posSet_subset T.root hp
  let := hΛ.countable
  obtain ⟨D, hD, hnz⟩ := hΛ.fundamentalDomain volume
  have hd : ZLattice.covolume Λ volume = volume.real D :=
    congrArg ENNReal.toReal (hD.covolume_eq_volume volume)
  let A : B.TruncationData N :=
    { P := ⟨P, hP⟩
      Q := Q
      face := hQ
      space := hspace
      Γ := Λ.toAddSubgroup
      D := D
      fundamental := hD
      covolume := hnz
      S := S
      i := i
      χ := χ }
  rw [hd] at hb
  refine ⟨A, b, hb, hn, ae_restrict_of_ae ?_⟩
  filter_upwards [hs] with ξ hξ
  obtain ⟨z, hz, hH⟩ := hξ
  exact ⟨z, (A.spectrum_iff (hB A.P) b q r ξ z).mpr hz, hH⟩

end LeviBlock

namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}

/-- The lattice used in truncating the row at `N` is the projected cocharacter group. -/
def faceLattice (e : V ≃ₗ[ℝ] RealCocharacters D) (N : h.Interval) :
    Submodule ℤ ↥((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ) :=
  (HeightBlock.faceVector (heightVector e σ M) (inside e σ N.roots)).range

theorem IntegralRow.genericSpectrum {B : LeviBlock.{w,x,y} T} (hB : IntegralRow B)
    (he : InvariantFrame σ e) {N : h.Interval} {c : ℂ} {q r n : ℕ} {H : ℂ → Prop}
    (hs : B.LatticeSpectrum N (faceLattice e N) c q r n H) : B.GenericSpectrum N c q r n H :=
  LeviBlock.GenericSpectrum.of_lattice (faceVector_hasLatticeBasis he N.contains)
    (fun P => IntegralHeights.integralBase hB P (inside e σ N.roots)) hs

end InvariantCut
end Langlands.Endoscopy.Weighted
