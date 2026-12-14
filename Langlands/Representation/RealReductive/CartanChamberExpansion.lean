import Langlands.Representation.RealReductive.FixedCartanInterior
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
open Filter _root_.Topology
local notation "H" => R.cartanSliceSubalgebra 𝔱
variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  {J : Type*} [Fintype J] (b : R.cartanSubgroup 𝔱) (θ : G → ℂ) (Λ : J → (R.cartanSliceSubalgebra 𝔱) →ₗ[ℂ] ℂ)
local notation "L" => (fun i => R.cartanSliceRestrictForm 𝔱 (Λ i))
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
local notation "ι" => R.splitCartanInclusion 𝔱

/-- Availability of numerator germs in every regular position of a Cartan. -/
def HasRegularCartanNumerators : Prop :=
  ∀ g : G, R.IsRegular g → (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
    ∃ c, R.HasCartanSliceNumerator B (C.rho X₀) g θ Λ c

/-- Translation of coefficients when moving the base element forward by `x`. -/
def cartanForwardCoefficients (ρ : H →ₗ[ℂ] ℂ) (x : 𝔱) (c : J → ℂ) (i : J) : ℂ :=
  c i * Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ i) x) /
    Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x)

variable {R B C b θ Λ} {k l : R.cartanSubgroup 𝔱} {K : 𝔱} {c : J → ℂ}
  {d Z : ↥(𝔱.toSubmodule ⊓ R.pSpace)}

theorem HasRegularCartanNumerators.slice (hl : R.HasRegularCartanNumerators B C θ Λ)
    (ht : R.IsCartanSubalgebra 𝔱) (b : R.cartanSubgroup 𝔱) (x : 𝔱)
    (hx : R.IsRegular ((b : G) * R.cartanSlice 𝔱 x)) :
    ∃ c, R.HasCartanSliceNumerator B (C.rho X₀) ((b : G) * R.cartanSlice 𝔱 x) θ Λ c :=
  hl _ hx (R.adjoint_mul_cartanSlice_fixes ht (R.mem_cartanSubgroup.mp b.property) x)

theorem HasBasedCartanExpansion.forward (ht : R.IsCartanSubalgebra 𝔱)
    {x y : 𝔱} (he : (b : G) = (k : G) * R.cartanSlice 𝔱 x)
    (hg : R.HasBasedCartanExpansion B C k θ Λ (x + y) c) :
    R.HasBasedCartanExpansion B C b θ Λ y (R.cartanForwardCoefficients Λ (C.rho X₀) x c) := by
  have htend : Tendsto (fun z : 𝔱 => x + z) (𝓝 y) (𝓝 (x + y)) :=
    (continuous_const.add continuous_id).tendsto y
  unfold HasBasedCartanExpansion at hg ⊢
  filter_upwards [htend.eventually hg] with z hz
  change R.cartanSliceDenominator B C k (x + z) * θ _ = _ at hz
  rw [cartanSliceDenominator, map_add, Complex.exp_add, R.cartanSlice_add 𝔱 ht,
    ← mul_assoc (k : G), ← he, mul_assoc (Complex.exp _) (Complex.exp _),
    mul_assoc (Complex.exp _), schmidCartanWallExpansion] at hz
  apply mul_left_cancel₀ (Complex.exp_ne_zero (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x))
  rw [cartanSliceDenominator, hz, schmidCartanWallExpansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, Complex.exp_add, cartanForwardCoefficients, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _
    (Complex.exp_ne_zero _)]

theorem HasBasedCartanExpansion.exists_generic_shift (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (hk : (k : G) ∈ R.maximalCompact)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hloc : R.HasRegularCartanNumerators B C θ Λ)
    (hc : R.HasBasedCartanExpansion B C k θ Λ (ι d) c) :
    ∃ (K : 𝔱) (l : R.cartanSubgroup 𝔱), R.IsGenericCartanShift k l K ∧
      ∀ Y ∈ R.fixedOpenChamber k d, R.HasBasedCartanExpansion B C k θ Λ (K + ι Y) c := by
  have htend : Tendsto (fun z : 𝔱 => z + ι d) (𝓝 0) (𝓝 (ι d)) := by
    have h : Continuous (fun z : 𝔱 => z + ι d) := continuous_id.add continuous_const
    simpa only [zero_add] using h.tendsto 0
  have hev : ∀ᶠ z : 𝔱 in 𝓝 0, R.HasBasedCartanExpansion B C k θ Λ (z + ι d) c :=
    htend.eventually (eventually_eventually_nhds.mpr hc)
  obtain ⟨K, hK, l, hl⟩ := exists_genericCartanShift h₀ ht hk hev
  refine ⟨K, l, hl, fun Y hy => ?_⟩
  let f := fun T : ↥S => K + ι T
  have hf : Continuous f := continuous_const.add (ι).continuous_of_finiteDimensional
  have hs := (convex_fixedOpenChamber k d).isPreconnected.image f hf.continuousOn
  have hd : d ∈ R.fixedOpenChamber k d := fun _ h => h.2
  refine HasBasedCartanExpansion.continueOn ht.1 (hloc.slice ht.1 k) hs ?_
    ⟨d,hd,rfl⟩ ⟨Y,hy,rfl⟩ hK
  rintro z ⟨T, hT, rfl⟩
  exact hl.regular h₀ ht hg hT

namespace RealCartanRootTriple
variable {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α) {t : Finset (𝔱 →ₗ[ℝ] ℂ)}

theorem split_expansion_at_facet (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hb : R.IsFixedWallBasis k d t) (hf : R.IsFixedCartanFacet t α Z)
    (hl : R.IsGenericCartanShift k l K) (he : (b : G) = (l : G) * R.exp Z.val)
    (hw : IsRankOneCartanWall α b) (hloc : R.HasRegularCartanNumerators B C θ Λ)
    (hc : ∀ Y ∈ R.fixedOpenChamber k d, R.HasBasedCartanExpansion B C k θ Λ (K + ι Y) c) :
    ∀ᶠ p in 𝓝 (0 : rankOneRootKernel α × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (p.1.val + p.2 • P.coroot) *
        θ ((b : G) * R.cartanSlice 𝔱 (p.1.val + p.2 • P.coroot)) =
      schmidCartanWallExpansion L (R.cartanForwardCoefficients Λ (C.rho X₀) (K + ι Z) c)
        (p.1.val + p.2 • P.coroot) := by
  have ha := (hb.positive α hf.mem).1.1
  have hp := (P.isCartanWallChart_split ha hw).continue_positive h₀ ht (hloc.slice ht.1 b)
  obtain ⟨s, ⟨_, hs⟩, hmem⟩ := (hp.and (P.eventually_mem_fixedOpenChamber ht hb hf)).exists
  apply hs _
  have he' : (b : G) = (k : G) * R.cartanSlice 𝔱 (K + ι Z) := by
    rw [he, hl.eq, mul_assoc, R.cartanSlice_add 𝔱 ht.1]; rfl
  apply HasBasedCartanExpansion.forward ht.1 he'
  have h := hc _ hmem
  rw [map_add, map_smul, ← add_assoc] at h
  exact h

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
