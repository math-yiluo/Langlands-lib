import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagCharts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitValue

/-! # The common intertwiner and both functional equations for complete flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
open scoped NNReal

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

namespace SmoothModel.RootSpectrum

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R}

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

/-- One operator for all matching integrals and all nonzero inducing forms. -/
structure FlagComparison (D : RootSpectrum S) (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (t : S.ComplexDual)
    (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (j : CompactLabel S) (A : j.lift.Operator (onZero π) t) : Prop where
  form : ∃ ℓ : π.Space →L[ℂ] ℂ, ‖ℓ‖ = 1
  common : ∀ I : j.lift.IntegralData, I.Matches (D.splitMeasure j) (D.groundProduct a c hc j) →
    ∀ B, I.HasValue (onZero π) t B ↔ B = A
  equations : ∀ ℓ : π.Space →L[ℂ] ℂ, ℓ ≠ 0 →
    ∃ Ω : ∀ i : CompactLabel S, ∀ z, Whittaker.functionals U χ (Ind i.pair (i.lift.act (onZero π)) z),
      (∀ i, EntireJacquet (cells i) χ (i.lift.act (onZero π)) ℓ.toLinearMap (Ω i) ∧
        ∀ z, Ω i z ≠ 0) ∧
      j.lift.WhittakerEquation (onZero π) t A (Ω (baseLabel S) t) (Ω j (j.lift.parameter t)) ∧
      ∀ ε : CompactLabel S, (labeling S).pos (baseLabel S) = (labeling S).pos ε →
        ∀ hε : ε.lift.Carries, j.lift.ExceptionalEquation (onZero π) t ε.lift hε A
          (Ω ε (ε.lift.parameter t)) (Ω j (j.lift.parameter t))

end SmoothModel.RootSpectrum

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  {D : RootSpectrum P.pair} {cells : CompactLabel P.pair → JacquetCell U}
  [MeasurableSpace P.pair.zeroLevi.zeroGroup] [BorelSpace P.pair.zeroLevi.zeroGroup]
  {μ : Measure P.pair.zeroLevi.zeroGroup} {t : P.pair.ComplexDual}
  (d : InducingDatum π t μ) (s : D.FlagCharts (onZero π) cells χ)
  {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} {j : CompactLabel P.pair}

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P.pair.zeroLevi.zeroGroup]
    [BorelSpace P.pair.zeroLevi.zeroGroup] in
private theorem unit_form (hi : (onZero π).IsIrreducible) : ∃ ℓ : π.Space →L[ℂ] ℂ, ‖ℓ‖ = 1 := by
  let : Nontrivial π.Space := hi.1
  obtain ⟨ℓ,hℓ,_⟩ := exists_dual_vector' ℂ (0 : π.Space)
  exact ⟨ℓ,hℓ⟩

include hl d s

theorem unique_value (r : D.RealTrace a c hc j) : ∃! A, r.splitData.HasValue (onZero π) t A := by
  obtain ⟨ℓ,hℓ⟩ := P.unit_form d.irreducible
  have hn : ℓ ≠ 0 := norm_ne_zero_iff.mp (hℓ.symm ▸ one_ne_zero)
  exact (P.geometry hl d.irreducible d.unitary s ℓ).exists_unique_value hn r d
    (I := r.splitData) r.splitData.matches_self

variable (h : CuspidalJacquetExistence.{u,v,b})

include h

theorem comparison (r : D.RealTrace a c hc j) (hr : ∀ ℓ, LeviSymmetry π ℓ j) :
    ∃! A, D.FlagComparison π cells χ t a c hc j A := by
  obtain ⟨A,hA,_⟩ := P.unique_value hl d s r
  refine ⟨A, ⟨P.unit_form d.irreducible,fun I hm B => hA.eq_of_matches d.unitary hm,?_⟩,?_⟩
  · intro ℓ hn
    exact (P.geometry hl d.irreducible d.unitary s ℓ).equations hn r d
      (I := r.splitData) r.splitData.matches_self h (hr ℓ) hA
  · intro B hB
    exact ((hB.common r.splitData r.splitData.matches_self A).mp hA).symm

theorem ordinary_comparison (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (r : D.RealTrace a c hc ⟨P.pair,w,hk⟩) (he : π.IsEquivalent (w.actFull π)) :
    ∃! A, D.FlagComparison π cells χ t a c hc ⟨P.pair,w,hk⟩ A :=
  P.comparison hl d s h r (fun ℓ => P.ordinary_symmetry hl d.irreducible d.unitary ℓ w hk he)

theorem twisted_comparison (r : D.RealTrace a c hc j) {τ : G ≃* G}
    {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) :
    ∃! A, D.FlagComparison π cells χ t a c hc j A :=
  P.comparison hl d s h r (fun ℓ => P.twisted_symmetry hl d.irreducible d.unitary ℓ hτ he)

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
