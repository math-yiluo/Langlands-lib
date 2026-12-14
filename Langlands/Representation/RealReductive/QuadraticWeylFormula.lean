import Langlands.Representation.RealReductive.CartanQuadraticApproximation
import Langlands.Representation.RealReductive.SegmentQuadraticIntegral

/-! # Passage from a localized Weyl formula to quadratic comparison -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.QuotientIntegration
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {r : ℕ}

private local instance lieMeasurable (R : RealReductiveGroup A G) : MeasurableSpace R.lieAlgebra :=
  borel _
private local instance lieBorel (R : RealReductiveGroup A G) : BorelSpace R.lieAlgebra := ⟨rfl⟩

/-- The factor on a Cartan, including the inverse order from Weyl integration. -/
def quadraticWeylWeight (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (a : 𝔥 → ℂ)
    (W : R.lieAlgebra → ℂ) (X : 𝔥) : ℂ :=
  (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ * a X * W X

/-- Data of a localized Weyl identity. Measures and windows are fixed for
all tests. The last condition controls the error of compact approximation. -/
structure QuadraticWeylFormula (h₀ : R.zeroGroup = ⊤) (H : Fin r → LieSubalgebra ℝ R.lieAlgebra)
    (ν : ∀ i, Measure (LeftQuotient (R.cartanSubgroup (H i)))) (W : R.lieAlgebra → ℂ) where
  σ : Measure R.lieAlgebra
  haar : σ.IsAddHaarMeasure
  τ : ∀ i, Measure (H i)
  cartanHaar : ∀ i, (τ i).IsAddHaarMeasure
  a : ∀ i, H i → ℂ
  smooth : ∀ i, ContDiff ℝ ∞ (a i)
  compact : ∀ i, HasCompactSupport (a i)
  germ : ∀ i, a i =ᶠ[𝓝 0] 1
  test : ∀ f : R.zeroGroup → ℂ, R.IsSmoothOnZeroGroup f → HasCompactSupport f →
    (∀ i, Integrable (fun X => quadraticWeylWeight (H i) (a i) W X *
      R.weylOrbitalExp h₀ (H i) (ν i) f X) (τ i)) ∧
    ∃ b : R.lieAlgebra → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = f 1 ∧
      ∀ s, quadraticIntegral σ R.groupPhase b s = ∑ i,
        cartanQuadraticIntegral h₀ (H i) (ν i) (τ i) (quadraticWeylWeight (H i) (a i) W) f s
  error : ∀ i (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
    ∀ g : ℕ → R.zeroGroup → ℂ, (∀ k, R.schwartzSpace d (g k)) →
    (∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0)) →
    (∀ k, Integrable (fun X => quadraticWeylWeight (H i) (a i) W X *
      R.weylOrbitalExp h₀ (H i) (ν i) (g k) X) (τ i)) →
    Integrable (fun X => quadraticWeylWeight (H i) (a i) W X *
      R.weylOrbitalExp h₀ (H i) (ν i) f X) (τ i) →
    IsQuadraticError.{u} (LieAlgebra.rank ℝ R.lieAlgebra) (fun k =>
      cartanQuadraticIntegral h₀ (H i) (ν i) (τ i) (quadraticWeylWeight (H i) (a i) W) (g k) -
      cartanQuadraticIntegral h₀ (H i) (ν i) (τ i) (quadraticWeylWeight (H i) (a i) W) f)

namespace QuadraticWeylFormula

variable {h₀ : R.zeroGroup = ⊤} {H : Fin r → LieSubalgebra ℝ R.lieAlgebra}
  {ν : ∀ i, Measure (LeftQuotient (R.cartanSubgroup (H i)))} {W : R.lieAlgebra → ℂ}
  (q : QuadraticWeylFormula h₀ H ν W)

/-- The Cartan amplitude of the original Schwartz function. -/
def amplitude (i : Fin r) (f : R.zeroGroup → ℂ) (X : H i) : ℂ :=
  quadraticWeylWeight (H i) (q.a i) W X * R.weylOrbitalExp h₀ (H i) (ν i) f X

/-- The contribution of a single Cartan to the localized sum. -/
def term (i : Fin r) (f : R.zeroGroup → ℂ) : ℝ → ℂ :=
  quadraticIntegral (q.τ i) (R.compactCartanPhase (H i)) (q.amplitude i f)

theorem comparison {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f)
    {g : ℕ → R.zeroGroup → ℂ} (hg : ∀ k, R.schwartzSpace d (g k) ∧ HasCompactSupport (g k))
    (hl : ∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => g k 1) atTop (𝓝 (f 1)))
    (hi : ∀ i, Integrable (q.amplitude i f) (q.τ i)) :
    HasQuadraticComparison q.σ R.groupPhase (LieAlgebra.rank ℝ R.lieAlgebra) (f 1)
      (∑ i, q.term i f) := by
  have ht (k : ℕ) := q.test (g k) (hg k).1.1 (hg k).2
  choose b hb hbc hb0 he using fun k => (ht k).2
  refine ⟨b, r, fun i k => q.term i (g k) - q.term i f, hb, hbc, ?_, ?_, ?_⟩
  · simp_rw [hb0]
    exact h1
  · intro i
    exact q.error i d f hf g (fun k => (hg k).1) hl (fun k => (ht k).1 i) (hi i)
  · intro k s _
    simp only [he, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    rfl

/-- The constant on the group side depends on the measure and form alone. -/
theorem limit (hp : QuadraticStationaryPhaseStatement.{u})
    (hd : QuadraticDilationEstimateStatement.{u}) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ n : ℕ, n + LieAlgebra.rank ℝ R.lieAlgebra = Module.finrank ℝ R.lieAlgebra →
    ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
    ∀ g : ℕ → R.zeroGroup → ℂ, (∀ k, R.schwartzSpace d (g k) ∧ HasCompactSupport (g k)) →
    (∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0)) →
    Tendsto (fun k => g k 1) atTop (𝓝 (f 1)) →
    (∀ i, Integrable (q.amplitude i f) (q.τ i)) →
    Tendsto (dilationDifference n (quadraticNormalize (n + LieAlgebra.rank ℝ R.lieAlgebra)
      (∑ i, q.term i f))) (𝓝[>] 0) (𝓝 (c * f 1)) := by
  let := q.haar
  obtain ⟨c,hc,h⟩ := quadraticComparison_limit hp hd q.σ R.groupPhase R.groupPhase_symm
    R.groupPhase_nondegenerate
  exact ⟨c,hc,fun n hn _ _ hf _ hg hl h1 hi => h n _ hn _ _ (q.comparison hf hg hl h1 hi)⟩

variable {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {η : ∀ i, Measure (R.cartanSubgroup (H i))}
  [∀ i, (η i).IsHaarMeasure] [∀ i, IsMulRightInvariant (η i)]

theorem amplitude_eq_zero (i : Fin r) (hh : R.IsThetaStableCartan (H i))
    (hr : 0 < R.splitRank (H i)) (hc : IsCompatible (R.cartanSubgroup (H i)) μ (η i) (ν i))
    {f : R.zeroGroup → ℂ} (hv : R.HasVanishingSplitOrbitalIntegrals f) :
    q.amplitude i f = 0 := by
  funext X
  simp [amplitude,hv.weylOrbitalExp_eq_zero h₀ hh hr hc]

theorem term_eq_zero (i : Fin r) (hh : R.IsThetaStableCartan (H i))
    (hr : 0 < R.splitRank (H i)) (hc : IsCompatible (R.cartanSubgroup (H i)) μ (η i) (ν i))
    {f : R.zeroGroup → ℂ} (hv : R.HasVanishingSplitOrbitalIntegrals f) :
    q.term i f = 0 := by
  funext s
  simp [term, q.amplitude_eq_zero (η := η) i hh hr hc hv, quadraticIntegral]

theorem reduce_to_single (i : Fin r) (hh : ∀ j, R.IsThetaStableCartan (H j))
    (hr : ∀ j, j ≠ i → 0 < R.splitRank (H j))
    (hc : ∀ j, IsCompatible (R.cartanSubgroup (H j)) μ (η j) (ν j))
    {f : R.zeroGroup → ℂ} (hv : R.HasVanishingSplitOrbitalIntegrals f)
    (hi : Integrable (q.amplitude i f) (q.τ i)) :
    (∀ j, Integrable (q.amplitude j f) (q.τ j)) ∧ ∑ j, q.term j f = q.term i f := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j; exact hi
    rw [q.amplitude_eq_zero (η := η) j (hh j) (hr j h) (hc j) hv]
    exact integrable_zero _ _ _
  · exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ h =>
      q.term_eq_zero (η := η) j (hh j) (hr j h) (hc j) hv

include q in
/-- If every Cartan term is split, the group limit is zero. -/
theorem zero_of_split (hp : QuadraticStationaryPhaseStatement.{u})
    (hd : QuadraticDilationEstimateStatement.{u}) (hh : ∀ i, R.IsThetaStableCartan (H i))
    (hr : ∀ i, 0 < R.splitRank (H i))
    (hc : ∀ i, IsCompatible (R.cartanSubgroup (H i)) μ (η i) (ν i))
    {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f)
    (hv : R.HasVanishingSplitOrbitalIntegrals f)
    {g : ℕ → R.zeroGroup → ℂ} (hg : ∀ k, R.schwartzSpace d (g k) ∧ HasCompactSupport (g k))
    (hl : ∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => g k 1) atTop (𝓝 (f 1))) : f 1 = 0 := by
  obtain ⟨c,hc',h⟩ := q.limit hp hd
  have hi (i : Fin r) : Integrable (q.amplitude i f) (q.τ i) := by
    rw [q.amplitude_eq_zero (η := η) i (hh i) (hr i) (hc i) hv]
    exact integrable_zero _ _ _
  have he : ∑ i, q.term i f = 0 := Finset.sum_eq_zero fun i _ =>
    q.term_eq_zero (η := η) i (hh i) (hr i) (hc i) hv
  have hlim := h _ (Nat.sub_add_cancel (LieAlgebra.rank_le_finrank ℝ R.lieAlgebra)) d f hf g hg hl h1 hi
  have hz (n m : ℕ) : dilationDifference n (quadraticNormalize m 0) = 0 := by
    induction n with
    | zero => funext s; simp [dilationDifference, quadraticNormalize]
    | succ n ih => funext s; simp [dilationDifference, ih]
  rw [he, hz] at hlim
  have hcz : c * f 1 = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  exact (mul_eq_zero.mp hcz).resolve_left hc'

end QuadraticWeylFormula
end Langlands.RealReductive.RealReductiveGroup
