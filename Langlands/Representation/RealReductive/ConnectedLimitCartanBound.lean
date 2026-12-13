import Langlands.Representation.RealReductive.CartanCompactRegularTrace

/-! # From Cartan exponents and split descent to the Weyl bound for connected limits -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.Analysis Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

/-- Finite exponential germs on each θ-stable Cartan, with nonpositive real
exponent on the split direction of the base point whenever the coefficient is nonzero. -/
def HasNonpositiveCartanExponents (θ : G → ℂ) : Prop :=
  ∀ 𝔱, R.IsThetaStableCartan 𝔱 →
    ∃ (X₀ : R.cartanSliceSubalgebra 𝔱) (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)
      (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (J : Type j) (_ : Fintype J)
      (Λ : J → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ),
      ∀ (b : R.cartanCompactPart 𝔱) (d : 𝔱), (d : R.lieAlgebra) ∈ R.pSpace →
        let g := ((b : R.zeroGroup) : G) * R.cartanSlice 𝔱 d
        R.IsRegular g → ∃ κ, R.HasCartanSliceNumerator B (C.rho X₀) g θ Λ κ ∧
          ∀ i, κ i ≠ 0 → (R.cartanSliceRestrictForm 𝔱 (Λ i) d).re ≤ 0


variable [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For the boundedness conclusion it suffices to know the Cartan signs for
the regular representative. -/
theorem exists_uniform_bound_of_eigendistribution (h₀ : R.zeroGroup = ⊤)
    (μ : Measure G) [μ.IsHaarMeasure] {D : Test →ₗ[ℂ] ℂ}
    (hD : IsHarishChandraInvariantEigendistribution I D)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D Reg θ)
    (hsign : R.HasNonpositiveCartanExponents.{u,v,j} θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  have hR := R.isInnerType_of_connectedSpace
  refine R.exists_uniform_bound_of_cartanSliceNumerators hR h₀ θ ?_ hsign
  intro x g hg
  have hx : R.IsRegular (x * g * x⁻¹) := by
    change R.weylDiscriminant (x * g * x⁻¹) ≠ 0
    rwa [R.weylDiscriminant_conjugate]
  exact hθ.conjugation_eq_on_regular μ (R.isHarishChandraClass hR) hD.1 g x
    (R.isHarishChandraRegular_of_isRegular hR hg) (R.isHarishChandraRegular_of_isRegular hR hx)

namespace IsLimitOfDiscreteSeries

variable {R} {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

set_option maxHeartbeats 1200000 in
/-- Local extension at split points under the local Weyl bound, together with the
signs for the local trace densities, gives the full regular character estimate. -/
theorem exists_bounded_character_of_split_and_exponents (hirr : δ.IsIrreducible)
    (hsplit : ∀ (a : G), IsCompl (LinearMap.range (conjugationDifference I a))
        (LinearMap.ker (conjugationDifference I a)) →
      IsHarishChandraInvariantEigendistribution I (hlim.manifoldTrace μ) →
      ∀ θ : G → ℂ, IsSmoothHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) Reg θ →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ g in 𝓝 a, IsHarishChandraRegular I g →
        Real.sqrt |(shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I g)| *
          ‖θ g‖ ≤ M) →
      ∃ U : Opens G, a ∈ U ∧ ∃ η : G → ℂ,
        IsLocalHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) U η)
    (hsign : ∀ θ : G → ℂ, IsLocalRegularTraceDensity (R := R) δ 1 μ θ →
      R.HasNonpositiveCartanExponents.{u,v,j} θ) :
    ∃ (Θ : R.zeroGroup → ℂ) (M : ℝ), IsRegularCharacterFunction δ 1 μ Θ ∧ 0 ≤ M ∧
      ∀ x : R.zeroGroup, R.IsRegular (x : G) →
        Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ M := by
  let := hlim.ambientHaar_isHaarMeasure μ
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  have hD := hlim.eigendistribution μ hirr
  obtain ⟨θ, hθ⟩ := hlim.exists_smoothRepresentative μ hirr
  have hl := R.hasLocallyBoundedWeylNumerator_of_eigendistribution h₀ (hlim.ambientHaar μ) hD hθ
  have hχ := hlim.regularCharacter_of_splitLocalHaar μ hθ
    (fun a ha => hsplit a ha hD θ hθ (hl a))
  obtain ⟨M, hM, hb⟩ := R.exists_uniform_bound_of_eigendistribution h₀ (hlim.ambientHaar μ) hD hθ
    (hsign θ (hlim.localTrace_of_smoothRepresentative μ hθ))
  exact ⟨_, M, hχ, hM, fun x => hb x⟩

end IsLimitOfDiscreteSeries
end Langlands.RealReductive.RealReductiveGroup
