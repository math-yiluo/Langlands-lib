import Langlands.Representation.RealReductive.CompactCartanVermaSignature
import Langlands.Representation.RealReductive.CompactVermaUpperVanishing
import Langlands.Representation.RealReductive.ZuckermanFundamentalSeries

/-! # Unitarity and the remaining irreducibility condition in a fixed chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)

local notation "hd" => (Exists.intro X₀ (And.intro hX hΔ) : R.IsPositiveSystem 𝔱 Δ)
local notation "q" => Finset.card (R.compactPositiveRootsFinset ht hd)
local notation "t" => R.complexCartanInK ht
local notation "X" μ:max => middleVermaModule R ht hX hΔ μ

/-- Irreducibility of the middle degree construction on all the admissible
parameters of one chamber. -/
def IsIrreducibleMiddleFamily : Prop :=
  ∀ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔱 lam → Δ = R.positiveRootsOfForm 𝔱 lam →
    R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ) →
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam) →
    (X lam).IsIrreducible

variable [ConnectedSpace G]

set_option maxHeartbeats 1200000 in
theorem middleVermaModule_unitarizable (lam : 𝔱 →ₗ[ℝ] ℂ)
    (hp : Δ = R.positiveRootsOfForm 𝔱 lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    R.harishChandraPair.IsUnitarizable (X lam).compactAction (X lam).lieAction := by
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hd hint
  have hs : R.IsStrictlyDominant 𝔱 Δ lam := by
    rw [hp]
    exact fun _ h => h.2
  refine R.lowestVerma_unitarizable_of_concentration ht hd hX hΔ lam him hs ?_
  intro E _ i hi
  rcases hi.lt_or_gt with h | h
  · exact lowestVerma_vanish_below R ht hX hΔ lam E i h
  · exact lowestVerma_vanish_above R ht hX hΔ lam him (fun a ha => (hs a ha).le) E i h

set_option maxHeartbeats 1200000 in
theorem family_of_irreducibleMiddle (h : IsIrreducibleMiddleFamily R ht hX hΔ) :
    IsFundamentalSeriesFamily R Δ X₀ t q := by
  intro lam hr hp hint hK
  exact ⟨⟨h lam hr hp hint hK, middleVermaModule_admissible R ht hX hΔ lam,
    middleVermaModule_unitarizable R ht hX hΔ lam hp hint⟩,
    middleVermaModule_blattner R ht hX hΔ lam hp.symm hint⟩

end Langlands.RealReductive.Zuckerman
