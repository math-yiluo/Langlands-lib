import Langlands.Representation.RealReductive.CartanLengthMulComparison
import Langlands.Representation.RealReductive.CartanShiftBound
import Langlands.Representation.RealReductive.CartanSliceDiscriminant
import Langlands.Representation.RealReductive.SphericalXiDiscriminant

/-! # Polynomial bounds from character tests on a Cartan slice -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter Set
open scoped Classical ContDiff Manifold TensorProduct Topology
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem polynomial_of_shift_estimate (h₀ : R.zeroGroup = ⊤)
    (P : G → Prop) (f ψ : G → ℝ) (hψ : R.HasCartanPolynomialBoundOn ψ R.zeroGroup)
    (hs : ∀ (F : Ultrafilter ℕ) (g : ℕ → G), (∀ n, P (g n)) → (∀ n, 0 < f (g n)) →
      ∃ (z : G) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n in (F : Filter ℕ), f (g n) ≤ C * ψ (g n * z)) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ g : G, P g → f g ≤ C * (1 + R.cartanLength g) ^ d := by
  obtain ⟨K,m,hK,hψ⟩ := hψ
  suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, P g → f g ≤ C * (1 + R.cartanLength g) ^ m by
    obtain ⟨C,hC,h⟩ := this
    exact ⟨C,m,hC,by positivity,by simpa only [Real.rpow_natCast] using h⟩
  by_contra! h
  choose g hg hf using fun n : ℕ => h n (Nat.cast_nonneg n)
  have hp (n : ℕ) : 0 < f (g n) := by
    have := R.cartanLength_nonneg (g n)
    exact lt_of_le_of_lt (by positivity) (hf n)
  let F := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨z,C,hC,hz⟩ := hs F g hg hp
  obtain ⟨L,hL,hcomp⟩ := R.exists_one_add_cartanLength_le_mul
  let D := L * (1 + R.cartanLength z⁻¹)
  have hD : 0 < D := by have := R.cartanLength_nonneg z⁻¹; unfold D; positivity
  have ht : ∀ᶠ n : ℕ in (F : Filter ℕ), C * K * D ^ m ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,hn,hle⟩ := (hz.and ht).exists
  have h1 := R.cartanLength_nonneg (g n)
  have h2 := R.cartanLength_nonneg (g n * z)
  have hc : 1 + R.cartanLength (g n * z) ≤ D * (1 + R.cartanLength (g n)) := by
    have hcomp' := hcomp (g n * z) z⁻¹
    rw [mul_inv_cancel_right] at hcomp'
    simpa only [D, mul_assoc, mul_comm, mul_left_comm] using hcomp'
  apply (hf n).not_ge
  calc
    f (g n) ≤ C * ψ (g n * z) := hn
    _ ≤ C * (K * (1 + R.cartanLength (g n * z)) ^ m) :=
      mul_le_mul_of_nonneg_left (hψ _ (by rw [h₀]; trivial)) hC
    _ ≤ C * (K * (D * (1 + R.cartanLength (g n))) ^ m) := by gcongr
    _ = C * K * D ^ m * (1 + R.cartanLength (g n)) ^ m := by rw [mul_pow]; ring
    _ ≤ n * (1 + R.cartanLength (g n)) ^ m := by gcongr

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

/-- The test bound restricted to uniformly regular Cartan elements, with the
lower bound on a neighborhood in the Cartan algebra. -/
def HasCartanSliceTestBound (φ : G → ℝ) (Θ : G → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ W ∈ 𝓝 (0 : 𝔱), ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
    (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
    (∀ i : B.NegativeLetterIndex,
      δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖) →
    ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ b : ℝ, (∀ y ∈ W, R.IsRegular (g * R.cartanSlice 𝔱 y) ∧
      b ≤ (c * Θ (g * R.cartanSlice 𝔱 y)).re) → b ≤ φ g * C

local notation "a" => R.cartanSliceAdjointEigenvalue B
local notation "J" => B.NegativeLetterIndex

private theorem slice_regular (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {g : G} (hg : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) :
    R.IsRegular g ↔ ∀ i : J, a g i ≠ 1 := by
  let g' : R.zeroGroup := ⟨g,by rw [h₀]; trivial⟩
  exact R.isRegular_iff_sliceEigenvalue_ne B h𝔱 ⟨g',R.mem_cartanSubgroup.mpr hg⟩

private theorem slice_shift_eigenvalue (h𝔱 : R.IsThetaStableCartan 𝔱)
    {g : G} (hg : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (x : 𝔱) (i : J) :
    a (g * R.cartanSlice 𝔱 x) i = a g i * Complex.exp (R.cartanSliceWeight B i x) :=
  R.cartanSliceAdjointEigenvalue_mul_cartanSlice B h𝔱.1 hg x i

private theorem norm_shift_product (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {g : G} (hg : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (x : 𝔱) :
    ‖∏ i : J, (1 - a (g * R.cartanSlice 𝔱 x) i)‖ =
      Real.sqrt |R.weylDiscriminant (g * R.cartanSlice 𝔱 x)| *
        (Real.sqrt (∏ i : J, ‖a g i‖) * Real.sqrt (∏ i : J, ‖Complex.exp (R.cartanSliceWeight B i x)‖)) := by
  let h : R.zeroGroup := ⟨g * R.cartanSlice 𝔱 x, by rw [h₀]; trivial⟩
  let h' : R.cartanSubgroup 𝔱 := ⟨h,R.mem_cartanSubgroup.mpr (R.adjoint_mul_cartanSlice_fixes h𝔱.1 hg x)⟩
  refine (R.norm_sliceProduct B h𝔱 h').trans ?_
  change Real.sqrt |R.weylDiscriminant (g * R.cartanSlice 𝔱 x)| *
    Real.sqrt (∏ i : J, ‖a (g * R.cartanSlice 𝔱 x) i‖) = _
  simp only [R.slice_shift_eigenvalue B h𝔱 hg, norm_mul, Finset.prod_mul_distrib]
  rw [Real.sqrt_mul (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]

private theorem test_shift (h𝔱 : R.IsThetaStableCartan 𝔱)
    {φ : G → ℝ} {Θ : G → ℂ} (htest : R.HasCartanSliceTestBound B φ Θ)
    {x : 𝔱} {V : Set 𝔱} (hV : V ∈ 𝓝 x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
      (∀ i : J, δ * (1 + ‖a (g * R.cartanSlice 𝔱 x) i‖) ≤ ‖1 - a (g * R.cartanSlice 𝔱 x) i‖) →
      ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ b : ℝ, (∀ y ∈ V, R.IsRegular (g * R.cartanSlice 𝔱 y) ∧
        b ≤ ‖∏ i : J, (1 - a (g * R.cartanSlice 𝔱 x) i)‖ * (c * Θ (g * R.cartanSlice 𝔱 y)).re) →
        b ≤ ‖∏ i : J, (1 - a (g * R.cartanSlice 𝔱 x) i)‖ * (φ (g * R.cartanSlice 𝔱 x) * C) := by
  have hw : (fun y : 𝔱 => x + y) ⁻¹' V ∈ 𝓝 0 := by
    apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    simpa using hV
  obtain ⟨C,hC,h⟩ := htest δ hδ _ hw
  refine ⟨C,hC,fun g hg hgap c hc b hb => ?_⟩
  have hp : 0 < ‖∏ i : J, (1 - a (g * R.cartanSlice 𝔱 x) i)‖ := by
    apply norm_pos_iff.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hgap i))
  rw [← div_le_iff₀' hp]
  apply h _ (R.adjoint_mul_cartanSlice_fixes h𝔱.1 hg x) hgap c hc
  intro y hy
  have hy' := hb (x + y) hy
  rw [R.cartanSlice_add 𝔱 h𝔱.1, ← mul_assoc] at hy'
  exact ⟨hy'.1, (div_le_iff₀' hp).mpr hy'.2⟩

private theorem cancel_shift_factor {ε w d e t r z C : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (h : ε * (d * w * t) ≤ e * (w * r) * (z * C)) : d * t ≤ (r * C / ε) * (e * z) := by
  apply le_of_mul_le_mul_left _ hw
  apply le_of_mul_le_mul_left _ hε
  calc
    ε * (w * (d * t)) = ε * (d * w * t) := by ring
    _ ≤ e * (w * r) * (z * C) := h
    _ = ε * (w * (r * C / ε * (e * z))) := by field_simp

set_option maxHeartbeats 1500000 in
/-- A fixed finite-dimensional space of analytic numerators, together with the
slice test and a polynomial bound on the weighted majorant, gives a polynomial
bound on the weighted character throughout the regular Cartan subgroup. -/
theorem polynomialBound_of_cartanSlice_test (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {φ : G → ℝ} {Θ : G → ℂ} (htest : R.HasCartanSliceTestBound B φ Θ)
    (hφ : R.HasCartanPolynomialBoundOn (fun g => Real.sqrt |R.weylDiscriminant g| * φ g) R.zeroGroup)
    (ρ : 𝔱 →ₗ[ℝ] ℂ) {S : Submodule ℂ (𝔱 → ℂ)} [FiniteDimensional ℂ S]
    (han : ∀ f ∈ S, AnalyticOnNhd ℝ f univ)
    (hexp : ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) → R.IsRegular g →
      ∃ f ∈ S, ∀ y : 𝔱, (∀ t ∈ Icc (0 : ℝ) 1, R.IsRegular (g * R.cartanSlice 𝔱 (t • y))) →
        f y = Complex.exp (ρ y) * (∏ i : J, (1 - a (g * R.cartanSlice 𝔱 y) i)) *
          Θ (g * R.cartanSlice 𝔱 y)) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) → R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖Θ g‖ ≤ C * (1 + R.cartanLength g) ^ d := by
  simp only [← and_imp]
  apply R.polynomial_of_shift_estimate h₀ _ _ _ hφ
  intro F g hg hpos
  have hfix (n : ℕ) := (hg n).1
  let g' : ℕ → R.cartanSubgroup 𝔱 := fun n =>
    ⟨⟨g n, by rw [h₀]; trivial⟩, R.mem_cartanSubgroup.mpr (hfix n)⟩
  let α : J → 𝔱 →ₗ[ℝ] ℂ := fun i => R.cartanSliceWeight B i
  let v : J → ℕ → ℂ := fun i n => a (g n) i
  have he (i : J) (n : ℕ) : v i n = R.cartanRootCharacter 𝔱 (α i) (g' n) :=
    R.cartanSliceAdjointEigenvalue_eq_rootCharacter B h𝔱 (g' n) i
  have hne (i : J) (n : ℕ) : v i n ≠ 1 :=
    (R.slice_regular B h₀ h𝔱 (hfix n)).mp (hg n).2 i
  have hreg (n : ℕ) (y : 𝔱) : R.IsRegular (g n * R.cartanSlice 𝔱 y) ↔
      ∀ i : J, v i n * Complex.exp (α i y) ≠ 1 := by
    rw [R.slice_regular B h₀ h𝔱 (R.adjoint_mul_cartanSlice_fixes h𝔱.1 (hfix n) y)]
    simp only [R.slice_shift_eigenvalue B h𝔱 (hfix n), v, α]
  choose f hf hfn using fun n => hexp (g n) (hfix n) (hg n).2
  have hzero (n : ℕ) : f n 0 = (∏ i : J, (1 - a (g n) i)) * Θ (g n) := by
    rw [hfn n 0 (by intro t _; simpa using (hg n).2)]
    simp
  have hnz (n : ℕ) : (⟨f n,hf n⟩ : S) ≠ 0 := by
    have ht : Θ (g n) ≠ 0 := by
      intro ht
      have hp := hpos n
      simp [ht] at hp
    have hp : (∏ i : J, (1 - a (g n) i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hne i n).symm
    intro h
    have h' : f n 0 = 0 := congrArg (fun u : S => (u : 𝔱 → ℂ) 0) h
    rw [hzero] at h'
    exact mul_ne_zero hp ht h'
  obtain ⟨x,V,hV,c,hc,δ,ε,hδ,hε,hs⟩ := exists_cartan_shift_bound h𝔱 F g' α
    (R.isCartanRoot_sliceWeight B) v he hne ρ (fun n y => Θ (g n * R.cartanSlice 𝔱 y))
    han (fun n => ⟨f n,hf n⟩) hnz (by
      intro n y hy
      change f n y = _
      rw [hfn n y (fun t ht => (hreg n _).mpr (hy t ht))]
      simp only [R.slice_shift_eigenvalue B h𝔱 (hfix n), v, α])
  obtain ⟨C,hC,ht⟩ := R.test_shift B h𝔱 htest hV hδ
  let r := Real.sqrt (∏ i : J, ‖Complex.exp (α i x)‖)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨R.cartanSlice 𝔱 x, r * C / ε, by positivity, ?_⟩
  filter_upwards [hs] with n hn
  have hh := ht (g n) (hfix n) (by
    simp only [R.slice_shift_eigenvalue B h𝔱 (hfix n)]
    exact hn.1) c hc (ε * ‖f n 0‖) (by
      intro y hy
      refine ⟨(hreg n y).mpr (hn.2 y hy).1, ?_⟩
      simp only [R.slice_shift_eigenvalue B h𝔱 (hfix n)]
      exact (hn.2 y hy).2)
  rw [hzero, norm_mul, R.norm_shift_product B h₀ h𝔱 (hfix n)] at hh
  have hnprod : ‖∏ i : J, (1 - a (g n) i)‖ = Real.sqrt |R.weylDiscriminant (g n)| *
      Real.sqrt (∏ i : J, ‖a (g n) i‖) := R.norm_sliceProduct B h𝔱 (g' n)
  rw [hnprod] at hh
  have hw : 0 < Real.sqrt (∏ i : J, ‖a (g n) i‖) := by
    apply Real.sqrt_pos.mpr
    apply Finset.prod_pos
    intro i _
    change 0 < ‖v i n‖
    rw [he]
    exact norm_pos_iff.mpr (Units.ne_zero _)
  exact cancel_shift_factor hε hw hh

end Langlands.RealReductive.RealReductiveGroup
