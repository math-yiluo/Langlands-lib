import Langlands.Endoscopy.Weighted.CentralizerHitTrace
import Langlands.Endoscopy.Weighted.FaceHitTrace

/-! # Rational action counts for projected cocharacter lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open GMFamily MeasureTheory Nonstandard InvariantFrame
open scoped Classical
universe w x y z t s
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type s} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} (Y : A.ClassLabels χ d) (he : InvariantFrame σ e) (N : h.Interval)
  (Q : Finset (ambient e σ)) (c : ℂ) (q r : ℕ) (η : ambient e σ)
  {G : Type z} [CommGroup G] (C : CentralizerQuotient G) (n : ℕ)

local notation "Λ" => faceLattice e N

/-- Orbit table and projection for one twist, with the lattice and the projection
of the truncation parameter fixed by the Levi face. -/
abbrev FaceOrbits (l : S) :=
  Y.LiftedOrbits.{w,x,y,z,t,s} ((h.fixedSpaces e).flat N) Q (Λ).toAddSubgroup q
    (((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ).orthogonalProjectionOnto η) C n l

variable {Y N Q q η C n}

/-- After normalization, evaluating the face coefficients on a twist gives the
cardinality of the corresponding rational action groupoid. -/
theorem FaceOrbits.count {l : S} (W : FaceOrbits.{w,x,y,z,t,s} Y N Q q η C n l)
    (hc : c * ZLattice.covolume (Λ) volume = C.factor) (hd : (q : ℝ) ^ (r + n) * d = 1) :
    ∑ ψ : AddChar S ℂ, ψ l * faceHitTrace Y he N Q c q r η ψ = W.table.fibres.card := by
  let := Fintype.ofFinite S
  let : DiscreteTopology (Λ).toAddSubgroup := (faceVector_hasLatticeBasis he N.contains).discrete
  unfold faceHitTrace
  rw [hc, Y.hitTrace_count, HeightBlock.ChamberCells.ClassLabels.LiftedOrbits.count r W hd]

/-- Conversely, all twists determine every character coefficient. -/
theorem faceHitTrace_of_orbits (W : ∀ l, FaceOrbits.{w,x,y,z,t,s} Y N Q q η C n l)
    (hc : c * ZLattice.covolume (Λ) volume = C.factor) (hd : (q : ℝ) ^ (r + n) * d = 1)
    (f : AddChar S ℂ → ℂ) (hf : ∀ l, ∑ ψ : AddChar S ℂ, ψ l * f ψ = (W l).table.fibres.card)
    (ψ : AddChar S ℂ) : faceHitTrace Y he N Q c q r η ψ = f ψ := by
  let := Fintype.ofFinite S
  let : DiscreteTopology (Λ).toAddSubgroup := (faceVector_hasLatticeBasis he N.contains).discrete
  unfold faceHitTrace
  rw [hc]
  exact (Y.trace_of_lifted_orbits _ _ _ q r _ C n hd W f hf ψ).symm

end Langlands.Endoscopy.Weighted.InvariantCut
