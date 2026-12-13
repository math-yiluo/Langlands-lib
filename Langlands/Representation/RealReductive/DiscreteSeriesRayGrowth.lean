import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityProof
import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.PolynomialSphericalWeight
import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator
import Langlands.Representation.RealReductive.CartanExponentialGermBound

/-! # Polynomial Weyl bounds on translated split rays -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open scoped Classical ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Polynomial bound on the Weyl numerator at all regular points. -/
def HasPolynomialWeylBound (θ : G → ℂ) : Prop :=
  ∃ (M : ℝ) (n : ℕ), 0 ≤ M ∧ ∀ g : G, R.IsRegular g →
    Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M * (1 + R.cartanLength g) ^ n


/-- On a full slice the discrete series character has polynomial Weyl bound
for any choice of split character in the trace identity. -/
theorem hasPolynomialWeylBound_of_discreteSeries (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    (hirr : π.IsIrreducible) (hπ : IsDiscreteSeries R π μ)
    {χ : R.splitComponent →* ℂˣ} {θ : R.zeroGroup → ℂ}
    (hθ : IsRegularCharacterFunction π χ μ θ) :
    R.HasPolynomialWeylBound (θ ∘ (R.fullSliceEquiv h₀).symm) := by
  have htest (f : G → ℂ) (hf : f ∈ TestFunction R 1) : f ∈ TestFunction R χ :=
    (R.mem_testFunction_of_fullSlice h₀ hs).mpr ((R.mem_testFunction_of_fullSlice h₀ hs).mp hf)
  have hθ' : IsRegularCharacterFunction (R := R) π 1 μ θ :=
    ⟨hθ.1, fun f hf => hθ.2.1 f (htest f hf), fun f hf => hθ.2.2 f (htest f hf)⟩
  obtain ⟨M, d, hM, _, h⟩ := temperedCharacterBasicInequality R hR h₀ μ inferInstance π θ
    hirr (isTempered_of_isDiscreteSeries hπ) hθ'
  refine ⟨M, ⌈d⌉₊, hM, fun g hg => ?_⟩
  refine (h ((R.fullSliceEquiv h₀).symm g) hg).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (R.cartanLength_nonneg g))
    (Nat.le_ceil d)

open private Langlands.RealReductive.cartanLength_exp_smul_of_nonneg from
  Langlands.Representation.RealReductive.PolynomialSphericalWeight

/-- Along a right translate of a split exponential ray the bound is polynomial
in its real parameter. -/
theorem exists_polynomialBound_mul_exp {θ : G → ℂ} (hθ : R.HasPolynomialWeylBound θ)
    (g : G) (Y : R.lieAlgebra) (hY : Y ∈ R.pSpace) :
    ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      let a := g * R.exp (t • Y)
      R.IsRegular a → Real.sqrt |R.weylDiscriminant a| * ‖θ a‖ ≤ C * t ^ n := by
  obtain ⟨M, n, hM, hb⟩ := hθ
  obtain ⟨L, hL, hcomp⟩ := R.exists_cartanLength_mul_le
  let K := 1 + L * (R.cartanLength g + R.cartanLength (R.exp Y))
  refine ⟨M * K ^ n, n, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  intro a ha
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hlen : R.cartanLength (R.exp (t • Y)) = t * R.cartanLength (R.exp Y) :=
    Langlands.RealReductive.cartanLength_exp_smul_of_nonneg (R := R) ⟨Y, hY⟩ ht0
  have hle : 1 + R.cartanLength a ≤ K * t := by
    refine (add_le_add_right (hcomp g (R.exp (t • Y))) 1).trans ?_
    rw [hlen]
    dsimp [K]
    have hp := mul_le_mul_of_nonneg_left ht (mul_nonneg hL.le (R.cartanLength_nonneg g))
    nlinarith only [hp, ht]
  have hpos : 0 ≤ 1 + R.cartanLength a := add_nonneg zero_le_one (R.cartanLength_nonneg a)
  refine (hb a ha).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hle n) hM

/-- An exponential germ continues along a ray on which all the germs have
the same finite list of exponents, allowing repetitions. -/
private theorem expansion_on_ray {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : J → V →ₗ[ℝ] ℂ) (f : V → ℂ) (c : J → ℂ) (x Y : V)
    (hx : f =ᶠ[𝓝 x] schmidCartanWallExpansion L c)
    (hloc : ∀ t : ℝ, 0 ≤ t → ∃ b, f =ᶠ[𝓝 (x + t • Y)] schmidCartanWallExpansion L b)
    {t : ℝ} (ht : 0 ≤ t) : f (x + t • Y) = schmidCartanWallExpansion L c (x + t • Y) := by
  let r (s : ℝ) := x + s • Y
  have hS : IsPreconnected (r '' Ici 0) := isPreconnected_Ici.image r
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hloc' : ∀ z ∈ r '' Ici 0, ∃ b, f =ᶠ[𝓝 z] schmidCartanWallExpansion L b := by
    rintro z ⟨s, hs, rfl⟩
    exact hloc s hs
  obtain ⟨b, hb⟩ := hloc t ht
  have he := cartanGroupedCoefficient_eq_of_preconnected L f hS hloc'
    (show x ∈ r '' Ici 0 from ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl), by simp [r]⟩)
    (show x + t • Y ∈ r '' Ici 0 from ⟨t, ht, rfl⟩) hx hb
  rw [hb.eq_of_nhds, schmidCartanWallExpansion_grouped L b,
    schmidCartanWallExpansion_grouped L c, he]

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  (k : R.cartanCompactPart 𝔱) {J : Type*} [Fintype J] (Λ : J → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ)
local notation "k₀" => ((k : R.zeroGroup) : G)

set_option maxHeartbeats 1500000 in
/-- If arbitrarily small perturbations give an open family of regular rays,
the numerator germ has polynomial growth on such a family. -/
theorem exists_polynomialBound_cartanExpansion (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) {θ : G → ℂ} (hθ : R.HasPolynomialWeylBound θ)
    (hloc : ∀ z : 𝔱, R.IsRegular (k₀ * R.cartanSlice 𝔱 z) →
      ∃ b, R.HasCartanSliceNumerator B (C.rho X₀) (k₀ * R.cartanSlice 𝔱 z) θ Λ b)
    (d Y : 𝔱) (hY : (Y : R.lieAlgebra) ∈ R.pSpace) {c : J → ℂ}
    (hexp : R.HasCartanSliceNumerator B (C.rho X₀) (k₀ * R.cartanSlice 𝔱 d) θ Λ c)
    (hreg : ∀ V ∈ 𝓝 (0 : 𝔱), ∃ U : Set 𝔱, U ⊆ V ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → R.IsRegular
        (k₀ * R.cartanSlice 𝔱 d * R.cartanSlice 𝔱 (x + t • Y))) :
    ∃ U : Set 𝔱, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∃ (M : ℝ) (n : ℕ),
      ∀ᶠ t : ℝ in atTop,
        ‖∑ j, c j * Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ j) (x + t • Y))‖ ≤ M * t ^ n := by
  let f := R.cartanSliceNormalizedNumerator B C k θ
  let L (j : J) := R.cartanSliceRestrictForm 𝔱 (Λ j)
  let a := Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) d)
  let b (j : J) := a * c j / Complex.exp (L j d)
  have hd : f =ᶠ[𝓝 d] schmidCartanWallExpansion L b :=
    R.cartanSliceNormalizedNumerator_germ B C k Λ ht.1 hexp
  have hadd : Tendsto (fun z : 𝔱 => d + z) (𝓝 0) (𝓝 d) := by
    have hc : Continuous (fun z : 𝔱 => d + z) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  have hpatch : ∀ᶠ x in 𝓝 (0 : 𝔱), f =ᶠ[𝓝 (d + x)] schmidCartanWallExpansion L b :=
    hadd.eventually (eventually_eventually_nhds.mpr hd)
  obtain ⟨U, hU, ho, hn, hr⟩ := hreg _ hpatch
  refine ⟨U, ho, hn, fun x hx => ?_⟩
  have hr' (t : ℝ) (ht' : 0 ≤ t) : R.IsRegular (k₀ * R.cartanSlice 𝔱 (d + x + t • Y)) := by
    rw [add_assoc, R.cartanSlice_add 𝔱 ht.1, ← mul_assoc]
    exact hr x hx t ht'
  have hloc' (t : ℝ) (ht' : 0 ≤ t) :
      ∃ b', f =ᶠ[𝓝 (d + x + t • Y)] schmidCartanWallExpansion L b' := by
    obtain ⟨b', hb'⟩ := hloc _ (hr' t ht')
    exact ⟨_, R.cartanSliceNormalizedNumerator_germ B C k Λ ht.1 hb'⟩
  have he (z : 𝔱) : schmidCartanWallExpansion L b (d + z) =
      a * ∑ j, c j * Complex.exp (L j z) := by
    rw [schmidCartanWallExpansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [b]
    rw [map_add, Complex.exp_add, ← mul_assoc, div_mul_cancel₀ _ (Complex.exp_ne_zero _), mul_assoc]
  obtain ⟨M, n, hm⟩ := R.exists_polynomialBound_mul_exp hθ (k₀ * R.cartanSlice 𝔱 (d + x)) Y hY
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  refine ⟨M / ‖a‖, n, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (0 : ℝ)] with t hmt ht'
  have hval := expansion_on_ray L f b (d + x) Y (hU hx) hloc' ht'
  rw [add_assoc d x, he] at hval
  have hbound : ‖f (d + x + t • Y)‖ ≤ M * t ^ n := by
    dsimp only [f]
    rw [R.norm_cartanSliceNormalizedNumerator B C k h₀ ht]
    have h := hr' t ht'
    rw [R.cartanSlice_add 𝔱 ht.1, ← mul_assoc] at h ⊢
    exact hmt h
  rw [add_assoc d x, hval, norm_mul] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
  exact hbound

end Langlands.RealReductive.RealReductiveGroup
