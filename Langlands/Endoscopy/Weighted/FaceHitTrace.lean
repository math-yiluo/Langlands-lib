import Langlands.Endoscopy.Weighted.HitTrace
import Langlands.Endoscopy.Weighted.TruncationPosition

/-! # Coefficients on the projected cocharacter lattice of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open GMFamily MeasureTheory Nonstandard InvariantFrame
open scoped Classical
universe w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type*} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} (Y : A.ClassLabels χ d) (he : InvariantFrame σ e) (N : h.Interval)
  (Q : Finset (ambient e σ)) (c : ℂ) (q r : ℕ) (η : ambient e σ)

local notation "Λ" => faceLattice e N

/-- The finite coefficient at the projection of `η` to the relative space, with the
covolume inserted before taking the Fourier transform. -/
def faceHitTrace (ψ : AddChar S ℂ) : ℂ :=
  letI := Fintype.ofFinite S
  letI : DiscreteTopology (Λ).toAddSubgroup := (faceVector_hasLatticeBasis he N.contains).discrete
  Y.hitTrace ((h.fixedSpaces e).flat N) Q (Λ).toAddSubgroup (c * ZLattice.covolume (Λ) volume) q r
    (((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ).orthogonalProjectionOnto η) ψ

theorem faceHitTrace_eq {ψ θ : AddChar S ℂ} (hψ : ∀ u, ψ (Y.inv u) = θ (Y.inv u)) :
    faceHitTrace Y he N Q c q r η ψ = faceHitTrace Y he N Q c q r η θ := by
  unfold faceHitTrace
  let := Fintype.ofFinite S
  let : DiscreteTopology (Λ).toAddSubgroup := (faceVector_hasLatticeBasis he N.contains).discrete
  exact Y.hitTrace_eq _ _ _ _ _ _ _ hψ

/-- If the coefficient in the labelling character is constant in general position,
it gives the normalized measured value at `N`. -/
theorem faceHitTrace_count (hi : IntegralRow B) (hm : B.MeasurableDifferences)
    (hQ : Q ∈ faces T.R ((h.fixedSpaces e).flat ⊥))
    (hs : faceSpace T.R ((h.fixedSpaces e).flat ⊥) Q = ((h.fixedSpaces e).flat N)) {z : ℂ}
    (hz : ∀ η, InGeneralPosition e T N η → faceHitTrace Y he N Q c q r η χ = z) :
    z = c * (q : ℂ) ^ r / Nat.card S * B.value N := by
  let := Fintype.ofFinite S
  obtain ⟨p, hp, -⟩ := mem_faces_iff.mp hQ
  obtain ⟨P, hP, -⟩ := exists_parabolic_posSet_subset T.root hp
  let P₀ : parabolics T.R ((h.fixedSpaces e).flat ⊥) := ⟨P, hP⟩
  have hb : B.block.IntegralBase P₀ ((h.fixedSpaces e).flat N) (Λ).toAddSubgroup :=
    IntegralHeights.integralBase hi P₀ (inside e σ N.roots)
  have hl : HasLatticeBasis (Λ) := faceVector_hasLatticeBasis he N.contains
  let := hl.countable
  let := hl.discrete
  obtain ⟨K, hK, hv⟩ := hl.fundamentalDomain volume
  have hvol : ZLattice.covolume (Λ) volume = volume.real K :=
    congrArg ENNReal.toReal (hK.covolume_eq_volume volume)
  let b : ℂ := c * ZLattice.covolume (Λ) volume
  have hscale : b / (volume.real K : ℂ) = c := by
    rw [show b = c * (volume.real K : ℂ) by unfold b; rw [hvol], mul_div_cancel_right₀]
    exact Complex.ofReal_ne_zero.mpr hv
  suffices z = b / (volume.real K : ℂ) * (q : ℂ) ^ r / Nat.card S * (B.based P₀).value N by
    rw [hscale] at this
    exact this
  apply (B.based P₀).count_of_truncated (i := Y.inv) (χ := χ)
    (HeightBlock.MeasurableDifferences.based P₀ hm) hQ hs hK hv rfl
  apply ae_restrict_of_ae
  filter_upwards [ae_lift_inGeneralPosition e T N] with ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  rw [← hz η hη]
  simp only [LeviBlock.based, HeightBlock.truncatedMass, hb.truncatedFace]
  exact Y.hitTrace_spectrum _ _ _ _ _ _ _ hb

end Langlands.Endoscopy.Weighted.InvariantCut
