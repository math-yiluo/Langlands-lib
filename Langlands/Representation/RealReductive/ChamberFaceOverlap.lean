import Langlands.Representation.RealReductive.ChamberFaceHolomorphicJets

/-! # Agreement on the complex chamber and face overlap -/

noncomputable section

set_option autoImplicit false

open Metric Set
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I]

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ

/-- The common domain of the complex chamber and a face tube. -/
def chamberFaceOverlap (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) : Set (Axes → ℂ) :=
  P.complexLogarithmicChamber I ∩ P.chamberFaceGermTube S a δ

theorem isOpen_chamberFaceOverlap (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) :
    IsOpen (P.chamberFaceOverlap S a δ) :=
  (P.isOpen_complexLogarithmicChamber I).inter (P.isOpen_chamberFaceGermTube S a δ)

theorem convex_chamberFaceOverlap (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) :
    Convex ℝ (P.chamberFaceOverlap S a δ) :=
  (P.convex_complexLogarithmicChamber I).inter (P.convex_chamberFaceGermTube S a δ)

/-- Every face tube centered on the closed complementary chamber meets the
open chamber in a point with real coordinates. -/
theorem exists_real_mem_chamberFaceOverlap {S : Set Δ} {a : Axes → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0) :
    ∃ b : Axes → ℝ, realCoordinateInclusion b ∈ P.chamberFaceOverlap S a δ := by
  classical
  let b : Axes → ℝ := Sum.elim (fun i => a (Sum.inl i))
    (fun j => if j ∈ S then a (Sum.inr j) else a (Sum.inr j) - δ / 2)
  have hbActive {j : Δ} (hj : j ∈ S) : b (Sum.inr j) = a (Sum.inr j) := by
    simp [b, hj]
  have hbCompl {j : Δ} (hj : j ∉ S) : b (Sum.inr j) = a (Sum.inr j) - δ / 2 := by
    simp [b, hj]
  have hbNeg (j : Δ) : b (Sum.inr j) < 0 := by
    by_cases hj : j ∈ S
    · rw [hbActive hj]
      exact (ha j hj).trans (neg_lt_zero.mpr P.chamberFaceDepth_pos)
    · rw [hbCompl hj]
      linarith [hn j hj]
  refine ⟨b, P.mem_complexLogarithmicChamber.mpr (fun j => ?_), ?_, ?_⟩
  · simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using hbNeg j
  · refine ⟨fun j hj => ?_, fun j _ => ?_⟩
    · simpa only [realCoordinateInclusion_apply, Complex.ofReal_re, hbActive hj] using ha j hj
    · simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using
        (hbNeg j).trans zero_lt_one
  · apply (dist_pi_lt_iff hδ).mpr
    intro i
    cases i with
    | inl i => simpa only [P.chamberFaceTransportBase_inl, realCoordinateInclusion_apply,
        dist_self] using hδ
    | inr j =>
      by_cases hj : j ∈ S
      · simpa only [P.chamberFaceTransportBase_apply_active a _ hj,
          realCoordinateInclusion_apply, dist_self] using hδ
      · rw [P.chamberFaceTransportBase_apply_compl a _ hj, realCoordinateInclusion_apply,
          realCoordinateInclusion_apply, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
          hbCompl hj]
        rw [show a (Sum.inr j) - δ / 2 - a (Sum.inr j) = -(δ / 2) by ring,
          abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ

/-- Holomorphic representatives of the same real logarithmic data on a
chamber and a face tube agree throughout their complex overlap. -/
theorem eqOn_chamberFaceOverlap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {S : Set Δ} {a : Axes → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    {q : (Axes → ℝ) → E} {F H : (Axes → ℂ) → E}
    (hF : DifferentiableOn ℂ F (P.complexLogarithmicChamber I))
    (hH : DifferentiableOn ℂ H (P.chamberFaceGermTube S a δ))
    (hFr : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.complexLogarithmicChamber I →
      F (realCoordinateInclusion x) = q x)
    (hHr : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.chamberFaceGermTube S a δ →
      H (realCoordinateInclusion x) = q x) :
    EqOn F H (P.chamberFaceOverlap S a δ) := by
  obtain ⟨b, hb⟩ := P.exists_real_mem_chamberFaceOverlap hδ ha hn
  have ho := P.isOpen_chamberFaceOverlap S a δ
  have hc := P.convex_chamberFaceOverlap S a δ
  exact eqOn_of_realCoordinateInclusion ho hc.isPreconnected hb
    (SeveralComplex.analyticOnNhd_of_differentiableOn ho (hF.mono inter_subset_left))
    (SeveralComplex.analyticOnNhd_of_differentiableOn ho (hH.mono inter_subset_right))
    (fun x hx => (hFr x hx.1).trans (hHr x hx.2).symm)

end Langlands.RealReductive.ParabolicPair
