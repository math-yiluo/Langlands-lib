import Langlands.Endoscopy.GenericIntertwining.DetectedWalls
import Langlands.Endoscopy.GenericIntertwining.AdjacentFace
import Langlands.Endoscopy.GenericIntertwining.PadicHeights

/-! # Detecting changes of parabolic by integral gradings -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight
open private exchange nonzero_restriction from Langlands.Endoscopy.GenericIntertwining.SignedChambers

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G} {η : Type*}
    {std : η → Parabolic G} {κ : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame κ n k G} {L : Levi κ n}

local notation "S" => parabolicsWithLevi std M

/-- Each parabolic with the fixed Levi stabilizes a filtration given by a split
central grading, and contains every group element preserving that filtration. -/
def GradedChambers (std : η → Parabolic G) (M : Subgroup G) (U : Frame κ n k G)
    (L : Levi κ n) : Prop :=
  ∀ Q ∈ parabolicsWithLevi std M, ∃ x ∈ L.splitCenter, ∀ H : Subgroup G,
    NonnegativeOn U H x ↔ H ≤ Q.P

theorem GradedChambers.le_of_subset (h : GradedChambers std M U L) (c : ChamberCones std M U L)
    {Q R : LeviParabolic M} (hQ : Q ∈ S) (hR : R ∈ S)
    (hsub : nilradicalWeights U L Q.P ⊆ nilradicalWeights U L R.P) : Q.P ≤ R.P := by
  obtain ⟨x, hx, he⟩ := h R hR
  have hp := (c.2 R hR x hx).mp ((he R.P).mpr le_rfl)
  exact (he Q.P).mp ((c.2 Q hQ x hx).mpr fun β hβ => hp β (hsub hβ))

theorem GradedChambers.detected (h : GradedChambers std M U L) (c : ChamberCones std M U L)
    (hu : U.Faithful) (hs : ∀ Q ∈ S, SignedChamber U L Q.P) : DetectedWalls std M U L := by
  intro Q hQ R hR hd
  change (separatingLevis std M Q R).ncard = 1 at hd
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
  have ht : T ∈ separatingLevis std M Q R := hT.symm ▸ Set.mem_singleton T
  by_contra hn
  have h₁ : Q.P ≤ R.P := by
    apply h.le_of_subset c hQ hR
    intro β hβ
    by_contra hb
    exact hn ⟨β, Finset.mem_sdiff.mpr ⟨hβ, hb⟩⟩
  have h₂ : R.P ≤ Q.P := by
    apply h.le_of_subset c hR hQ
    intro β hβ
    by_contra hb
    exact hn ⟨-β, exchange hu (hs R hR) (hs Q hQ) (Finset.mem_sdiff.mpr ⟨hβ, hb⟩)⟩
  exact ht.2 (congrArg (· ⊓ T) (le_antisymm h₁ h₂))

theorem PadicHeights.nonempty_of_weight [TopologicalSpace k]
    {ι : Type*} [Fintype ι] {A : M →* Multiplicative (ι → ℤ)} {q : ℝ} {wt : ι → Lattice n}
    (h : PadicHeights U L A q wt) {Q : Subgroup G} {β : Weight n}
    (hb : β ∈ nilradicalWeights U L Q) : Nonempty ι := by
  obtain ⟨hn, hr⟩ := nonzero_restriction hb
  obtain ⟨i, _⟩ := h.detects β (Finset.mem_image.mpr hr) hn
  exact ⟨i⟩

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
