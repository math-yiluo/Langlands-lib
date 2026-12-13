import Langlands.Representation.RealReductive.AdmissibleTraceDistribution
import Langlands.Representation.RealReductive.RegularCartanTraceRoundTrip
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof

/-! # The regular trace identity for admissible translations -/

open MeasureTheory

noncomputable section

open Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "Zχ" => R.envelopingCenter →ₐ[ℂ] ℂ

/-- Finite data for translation from `ξ` to `ζ` and back, in coordinates on
a Cartan fixed by `g`. The singular stabilizer has order `n`. -/
def HasCartanRoundTripData (K : Type i) [Fintype K]
    (D F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ D.Space]
    [FiniteDimensional ℂ F.Space] (ξ ζ : Zχ) (n : ℕ) (g : G) (h𝔱 : R.IsCartanSubalgebra 𝔱) : Prop :=
  ∃ (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (μ : K → H →ₗ[ℂ] ℂ) (c d : K → ℂ),
    ξ = R.cartanSliceParameterCharacter h𝔱 Λ₀ ∧ ζ = R.cartanSliceParameterCharacter h𝔱 Λ₁ ∧
    n = Nat.card {w : W // w.val Λ₀ = Λ₀} ∧
    Function.Injective (fun w : W => w.val Λ₁) ∧ IsUniqueWallShift W Λ₀ Λ₁ μ ∧
    (∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → c i * d i = 1) ∧
    R.HasCartanSliceTraceSum D g (-μ) c ∧ R.HasCartanSliceTraceSum F g μ d

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {π D F δ σ : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ D.Space]
  [FiniteDimensional ℂ F.Space] [ConnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
private theorem roundTrip_at_regular
    {ξ ζ : Zχ} {n : ℕ} {K : Type i} [Fintype K]
    {ν : Measure R.zeroGroup} [ν.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {Θ Θ' Θ'' : G → ℂ}
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (hs : R.lieSplitComponent = ⊥)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G} (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    (hdata : R.HasCartanRoundTripData K D F ξ ζ n g h𝔱)
    (hup : R.IsAdmissibleHilbertTensoringImage π D δ ζ)
    (hdown : R.IsAdmissibleHilbertTensoringImage δ F σ ξ)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {b : ℝ} (hb : HasKTypeMultiplicityBound R π b)
    (hΘ : IsLocalRegularTraceDensity π χ ν Θ) (hΘ' : IsLocalRegularTraceDensity δ χ ν Θ')
    (hΘ'' : IsLocalRegularTraceDensity σ χ ν Θ'')
    (heig : HasRegularEigenfunctionGerms Θ (R.expChartCentralCharacter ξ)) :
    Θ'' g = (n : ℂ) * Θ g := by
  obtain ⟨Λ₀, Λ₁, μ, c, d, rfl, rfl, rfl, hreg, h, hcd, htD, htF⟩ := hdata
  have hC := R.isSplitCartan_cartanSliceSubalgebra _ h𝔱
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  obtain ⟨X, hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  let : Finite W := hC.finite_rootReflectionGroup
  let : Fintype W := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact R.localRegularTraceDensity_roundTrip (𝔱 := 𝔱) (π := π) (δ := δ) (σ := σ)
    h₀ hR hs h𝔱 hX B C hg hfix Λ₀ Λ₁ μ hreg h c d hcd htD htF
    hup hdown hadm hgen hb hΘ hΘ' hΘ'' heig

set_option maxHeartbeats 2200000 in
/-- With compatible trace and shift data at every regular element, the two
admissible translations have a round-trip density equal to `n` times the
initial density on the entire regular set. -/
theorem exists_localRegularTraceDensity_roundTrip
    {ξ ζ : Zχ} {n : ℕ}
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (hs : R.lieSplitComponent = ⊥)
    (χ : R.splitComponent →* ℂˣ) (ν : Measure R.zeroGroup) [ν.IsHaarMeasure]
    (hup : R.IsAdmissibleHilbertTensoringImage π D δ ζ)
    (hdown : R.IsAdmissibleHilbertTensoringImage δ F σ ξ)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {b : ℝ} (hb : HasKTypeMultiplicityBound R π b)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ)
    {K : Type i} [Fintype K]
    (hdata : ∀ (g : G) (hg : R.IsRegular g),
      R.HasCartanRoundTripData (𝔱 := R.fixedSubalgebra g) K D F ξ ζ n g
        (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hR hg)) :
    ∃ Θ Θ' Θ'' : G → ℂ, IsLocalRegularTraceDensity π χ ν Θ ∧
      IsLocalRegularTraceDensity δ χ ν Θ' ∧ IsLocalRegularTraceDensity σ χ ν Θ'' ∧
      ∀ g : G, R.IsRegular g → Θ'' g = (n : ℂ) * Θ g := by
  obtain ⟨Θ, hΘ, heig⟩ :=
    R.exists_localRegularTraceDensity_with_centralGerms (π := π) hR h₀ hs χ ν hadm hb ξ hξ
  obtain ⟨_, Θ', _, _, hΘ', hu⟩ :=
    hup.exists_localRegularTraceDensity (χ := χ) (μ := ν) hR h₀ hs hadm hgen hb hΘ
      (R.hasSmoothLocalCharacterGerms_of_regularEigenfunctionGerms (ξ := ξ) hR heig) (J := Empty) Empty.elim
  obtain ⟨_, Θ'', _, _, hΘ'', _⟩ :=
    hdown.exists_localRegularTraceDensity_of_derivative (χ := χ) (μ := ν) (E := D)
      hR h₀ hs hup.1 (hup.isFinitelyGenerated hgen) (hup.hasKTypeMultiplicityBound hadm hb)
      hΘ' hu (J := Empty) Empty.elim
  refine ⟨Θ, Θ', Θ'', hΘ, hΘ', hΘ'', fun g hg => ?_⟩
  have h𝔱 := R.isCartanSubalgebra_fixedSubalgebra_of_innerType hR hg
  exact R.roundTrip_at_regular (ν := ν) (χ := χ) (ξ := ξ) (ζ := ζ)
    (D := D) (F := F) (𝔱 := R.fixedSubalgebra g) (π := π) (δ := δ) (σ := σ)
    h₀ hR hs h𝔱 hg (fun _ hy => R.mem_fixedSubalgebra.mp hy) (hdata g hg)
    hup hdown hadm hgen hb hΘ hΘ' hΘ'' heig

end Langlands.RealReductive.RealReductiveGroup
