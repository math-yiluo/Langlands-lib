import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Order.WellFoundedSet

/-! # Leading exponents of root-monoid expansions -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private noncomputable local instance positiveRootFintype :
    Fintype P.positiveRoots := P.positiveRoots_finite.fintype

/-- Sum of positive restricted roots with prescribed nonnegative integer multiplicities. -/
def positiveRootSum (n : P.positiveRoots → ℕ) : Module.Dual ℝ P.splitPart :=
  ∑ α, n α • (α : Module.Dual ℝ P.splitPart)

private theorem rootSum_mem (n : P.positiveRoots → ℕ) :
    positiveRootSum P n ∈ AddSubmonoid.closure P.positiveRoots :=
  AddSubmonoid.sum_mem _ fun α _ => nsmul_mem (AddSubmonoid.subset_closure α.property) _

private theorem exists_rootSum {η : Module.Dual ℝ P.splitPart}
    (hη : η ∈ AddSubmonoid.closure P.positiveRoots) : ∃ n, η = positiveRootSum P n := by
  have hrange : Set.range ((↑) : P.positiveRoots → Module.Dual ℝ P.splitPart) = P.positiveRoots :=
    Subtype.range_coe
  rw [← hrange] at hη
  exact AddSubmonoid.exists_of_mem_closure_range _ _ hη

private theorem rootSum_add (m n : P.positiveRoots → ℕ) :
    positiveRootSum P (m + n) = positiveRootSum P m + positiveRootSum P n := by
  simp only [positiveRootSum, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]

private theorem rootSum_apply_regular (n : P.positiveRoots → ℕ) :
    positiveRootSum P n P.regularElement = ∑ α, n α • α.val P.regularElement := by
  simp only [positiveRootSum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  exact map_nsmul (LinearMap.applyₗ (R := ℝ) P.regularElement) (n α) α.val

private theorem rootMonoid_pos {η : Module.Dual ℝ P.splitPart}
    (hη : η ∈ AddSubmonoid.closure P.positiveRoots) (h0 : η ≠ 0) :
    0 < η P.regularElement := by
  obtain ⟨n, rfl⟩ := exists_rootSum P hη
  have hn : ∃ α, 0 < n α := by
    by_contra! h
    apply h0
    have heq : n = 0 := funext fun α => Nat.eq_zero_of_le_zero (h α)
    simp [heq, positiveRootSum]
  obtain ⟨α, hα⟩ := hn
  rw [rootSum_apply_regular]
  apply Finset.sum_pos'
  · intro β _
    exact nsmul_nonneg β.property.2.le _
  · exact ⟨α, Finset.mem_univ _, nsmul_pos α.property.2 (Nat.ne_of_gt hα)⟩

private def realShift : Module.Dual ℝ P.splitPart →+ P.ComplexDual where
  toFun := ParabolicPair.ComplexDual.ofReal P
  map_zero' := LinearMap.comp_zero Complex.ofRealCLM.toLinearMap
  map_add' η ξ := LinearMap.comp_add η ξ Complex.ofRealCLM.toLinearMap

private theorem re_add_realShift (ν : P.ComplexDual) (η : Module.Dual ℝ P.splitPart) :
    ((ν + realShift P η) P.regularElement).re = (ν P.regularElement).re + η P.regularElement := by
  change (ν P.regularElement + (η P.regularElement : ℂ)).re = _
  rw [Complex.add_re, Complex.ofReal_re]

private theorem exists_finite_dominating_support (S B : Set P.ComplexDual)
    (hB : B.Finite) (hcover : ∀ ν ∈ S, ∃ μ ∈ B,
      ∃ η ∈ AddSubmonoid.closure P.positiveRoots, ν = μ - realShift P η) :
    ∃ T : Set P.ComplexDual, T.Finite ∧ T ⊆ S ∧ ∀ ν ∈ S, ∃ μ ∈ T,
      ∃ η ∈ AddSubmonoid.closure P.positiveRoots, ν = μ - realShift P η := by
  let shift (μ : P.ComplexDual) (n : P.positiveRoots → ℕ) :=
    μ - realShift P (positiveRootSum P n)
  let support (μ : P.ComplexDual) := shift μ ⁻¹' S
  let minima (μ : P.ComplexDual) := {n | Minimal (· ∈ support μ) n}
  have hfinite (μ : P.ComplexDual) : (minima μ).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro n hn m hm hne hle
    exact hne (le_antisymm hle (hm.2 hn.1 hle))
  let T := ⋃ μ ∈ B, shift μ '' minima μ
  refine ⟨T, hB.biUnion (fun μ _ => (hfinite μ).image _), ?_, ?_⟩
  · intro ν hν
    obtain ⟨μ, _, n, hn, rfl⟩ := Set.mem_iUnion₂.mp hν
    exact hn.1
  · intro ν hν
    obtain ⟨μ, hμ, η, hη, hνeq⟩ := hcover ν hν
    obtain ⟨n, rfl⟩ := exists_rootSum P hη
    have hn : n ∈ support μ := by
      change μ - realShift P (positiveRootSum P n) ∈ S
      rw [← hνeq]
      exact hν
    obtain ⟨m, hm, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (support μ)).exists_le_minimal hn
    have hdiff : m + (n - m) = n := by
      funext α
      exact Nat.add_sub_of_le (hm α)
    refine ⟨shift μ m, Set.mem_iUnion₂.mpr ⟨μ, hμ, m, hmin, rfl⟩,
      positiveRootSum P (n - m), rootSum_mem P _, ?_⟩
    have hadd := congrArg (positiveRootSum P) hdiff
    rw [rootSum_add] at hadd
    rw [hνeq, ← hadd, map_add]
    dsimp [shift]
    abel

/-- An expansion supported in finitely many translates of the negative positive-root monoid
has finitely many leading exponents, and they dominate its entire support. -/
theorem hasFiniteLeadingExponents_of_rootShifts {X : Type x} (E : CoefficientExpansion P X)
    (B : Set P.ComplexDual) (hB : B.Finite)
    (hcover : ∀ ν ∈ E.exponents, ∃ μ ∈ B,
      ∃ η ∈ AddSubmonoid.closure P.positiveRoots,
        ν = μ - ParabolicPair.ComplexDual.ofReal (P := P) η) :
    E.HasFiniteLeadingExponents := by
  obtain ⟨T, hT, hTS, hdom⟩ := exists_finite_dominating_support P E.exponents B hB hcover
  refine ⟨hT.subset ?_, ?_⟩
  · intro ν hν
    obtain ⟨μ, hμ, η, hη, hνeq⟩ := hdom ν hν.1
    by_cases h0 : η = 0
    · rw [h0, map_zero, sub_zero] at hνeq
      exact hνeq ▸ hμ
    · exfalso
      apply hν.2 η hη h0
      change ν + realShift P η ∈ E.exponents
      rw [hνeq, sub_add_cancel]
      exact hTS hμ
  · intro ν hν
    let above := {μ ∈ T | ∃ η ∈ AddSubmonoid.closure P.positiveRoots, ν = μ - realShift P η}
    have hnonempty : above.Nonempty := by
      obtain ⟨μ, hμ, η, hη, hνeq⟩ := hdom ν hν
      exact ⟨μ, hμ, η, hη, hνeq⟩
    obtain ⟨μ, hmax⟩ := (hT.subset (fun _ h => h.1 : above ⊆ T)).exists_maximalFor
      (fun ξ => (ξ P.regularElement).re) above hnonempty
    rcases hmax.1 with ⟨hμ, η, hη, hνeq⟩
    refine ⟨μ, ⟨hTS hμ, ?_⟩, η, hη, hνeq⟩
    intro δ hδ hδ0 hstep
    obtain ⟨τ, hτ, ξ, hξ, hτeq⟩ := hdom (μ + realShift P δ) hstep
    have hτabove : τ ∈ above := by
      refine ⟨hτ, ξ + (δ + η), add_mem hξ (add_mem hδ hη), ?_⟩
      calc
        ν = μ - realShift P η := hνeq
        _ = (μ + realShift P δ) - realShift P (δ + η) := by rw [map_add]; abel
        _ = τ - realShift P (ξ + (δ + η)) := by simp only [hτeq, map_add]; abel
    have hδpos := rootMonoid_pos P hδ hδ0
    have hξnonneg : 0 ≤ ξ P.regularElement := by
      by_cases h0 : ξ = 0
      · simp [h0]
      · exact (rootMonoid_pos P hξ h0).le
    apply hmax.not_gt hτabove
    have hτadd : τ = (μ + realShift P δ) + realShift P ξ := (eq_sub_iff_add_eq.mp hτeq).symm
    rw [hτadd, re_add_realShift, re_add_realShift]
    linarith

end Langlands.RealReductive.CoefficientExpansion
