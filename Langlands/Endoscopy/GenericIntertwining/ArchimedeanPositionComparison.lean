import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOutwardComparison

/-! # A common regular value across Whittaker positions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory Module
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
  SmoothModel.PhaseCoordinate

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {a : ℝˣ}

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {r : Set (Dual ℝ S.splitPart) → G}
  {π : HilbertRepresentation.{v,b} S.leviSubgroup} {t : S.ComplexDual}
  {j : CompactLabel S} {A B : j.lift.Operator (onZero π) t}

theorem GenericPosition.exists_haar {g : G} (h : GenericPosition S χ g) :
    ∃ μ : Measure U, μ.IsHaarMeasure := by
  have hU : IsClosed (U : Set G) := by
    have eq : (U : Set G) = (fun n => g⁻¹ * n * g) ⁻¹' (S.nilradicalSubgroup : Set G) :=
      Set.ext h.mem_iff
    rw [eq]
    exact S.isClosed_nilradicalSubgroup.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have := R.locallyCompactSpace
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  exact ⟨Measure.haar,inferInstance⟩

/-- At least one system of positions exists, and every outward chart system at the
specified ground parameter gives the comparison with the same operator. -/
structure PositionedComparison (π : HilbertRepresentation.{v,b} S.leviSubgroup) (t : S.ComplexDual)
    (a : ℝˣ) (j : CompactLabel S) (A : j.lift.Operator (onZero π) t) : Prop where
  positions : ∃ (U : Subgroup G) (χ : U →* ℂˣ) (r : Set (Dual ℝ S.splitPart) → G), ChamberPositions S χ a r
  comparison : ∀ (U : Subgroup G) (χ : U →* ℂˣ) cells, OutwardCharts S cells χ a →
    LocalComparison π cells χ t a j A

namespace PositionedComparison

theorem at_positions (p : PositionedComparison π t a j A) (C : ChamberPositions S χ a r)
    (μ : Measure U) (hμ : μ.IsHaarMeasure) : LocalComparison π (C.cells μ hμ) χ t a j A :=
  p.comparison U χ _ (C.charts μ hμ)

theorem unique (p : PositionedComparison π t a j A) {V : Subgroup G} {ξ : V →* ℂˣ}
    {cells : CompactLabel S → JacquetCell V} (q : LocalComparison π cells ξ t a j B) : A = B := by
  obtain ⟨U,χ,r,C⟩ := p.positions
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  exact (p.at_positions C μ hμ).unique q

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

theorem value_iff (p : PositionedComparison π t a j A) {D : RootSpectrum S}
    (d : D.Detected (onZero π) a) {I : j.lift.IntegralData}
    (hm : I.Matches (D.splitMeasure j) (D.groundProduct a (groundScale a) (groundScale_pos a) j)) :
    I.HasValue (onZero π) t B ↔ B = A := by
  obtain ⟨U,χ,r,C⟩ := p.positions
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  exact ((p.at_positions C μ hμ).comparison D d).common I hm B

theorem of_local (C : ChamberPositions S χ a r)
    (h : ∀ (V : Subgroup G) (ξ : V →* ℂˣ) cells, OutwardCharts S cells ξ a →
      ∃ B, LocalComparison π cells ξ t a j B) : ∃! A, PositionedComparison π t a j A := by
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  obtain ⟨A,p⟩ := h U χ _ (C.charts μ hμ)
  refine ⟨A,⟨⟨U,χ,r,C⟩,?_⟩,fun _ q => q.unique p⟩
  intro V ξ cells s
  obtain ⟨B,q⟩ := h V ξ cells s
  exact q.unique p ▸ q

end PositionedComparison
end SmoothModel

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary) {r : Set (Dual ℝ P.pair.splitPart) → G}
  (C : ChamberPositions P.pair χ a r) (h : CuspidalJacquetExistence.{u,v,b}) {j : CompactLabel P.pair}

include hl C h

theorem ordinary_positioned (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (he : π.IsEquivalent (w.actFull π)) :
    ∃! A, PositionedComparison π (P.phaseParameter hi hu) a ⟨P.pair,w,hk⟩ A :=
  PositionedComparison.of_local C fun _ _ _ s => (P.ordinary_outward hl hi hu s h w hk he).exists

theorem twisted_positioned {τ : G ≃* G} {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) :
    ∃! A, PositionedComparison π (P.phaseParameter hi hu) a j A :=
  PositionedComparison.of_local C fun _ _ _ s => (P.twisted_outward hl hi hu s h hτ he).exists

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
