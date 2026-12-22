import Langlands.Stabilization.Ordinary.Spectral.TruncatedSelection
import Langlands.Stabilization.Ordinary.Spectral.HeightDensity

/-! # Vanishing along the imaginary twists of a proper Levi -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace Topology ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {r k : ℝ}

/-- An affine family of imaginary twists. The Weyl element realizing the
Hermitian condition on the initial parameter fixes the twisting directions. -/
structure LeviFamily (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  base : V →L[ℝ] ℂ
  bound : ∀ v, (base v).re ≤ r * ‖v‖
  u : Y →L[ℝ] V
  inj : Function.Injective u
  symmetry : ∃ w : W, (∀ v, base (ρ w v) = -conj (base v)) ∧ ∀ y, ρ w (u y) = u y

namespace LeviFamily

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (M : LeviFamily ρ r Y)

/-- The whole affine family stays inside the same Hermitian strip. -/
def point (y : Y) : HermitianStrip ρ r where
  z := M.base + twist (M.u y)
  bound v := by simpa [twist_apply] using M.bound v
  hermitian := by
    obtain ⟨w, hw, hu⟩ := M.symmetry
    refine ⟨w, fun v => ?_⟩
    have h := (ρ w).inner_map_map v (M.u y)
    rw [hu] at h
    simp [twist_apply, hw, h, map_ofNat, add_comm]

theorem injective : Function.Injective M.point := by
  intro y z hyz
  have h : M.base + twist (M.u y) = M.base + twist (M.u z) :=
    congrArg HermitianStrip.z hyz
  exact M.inj (twist_injective (add_left_cancel h))

theorem finite [Finite W] (x : HermitianStrip ρ r) :
    {y | ∃ w : W, w • M.point y = x}.Finite := by
  refine ((Set.finite_range (fun w : W => w • x)).preimage M.injective.injOn).subset ?_
  rintro y ⟨w, rfl⟩
  exact ⟨w⁻¹, inv_smul_smul _ _⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ Y]

/-- Restrict a transformed test along the family. -/
def restriction (a : V → ℂ) (y : Y) : ℂ := laplace a (M.point y).z

theorem schwartz {a : V → ℂ} {N : ℝ} (ha : BoundedTest ρ N a) :
    ∃ β : 𝓢(Y, ℂ), (β : Y → ℂ) = M.restriction a := by
  obtain ⟨g, _, hg⟩ := laplace_schwartz ha.smooth ha.compact
  obtain ⟨K, _, hK⟩ := M.u.toLinearMap.injective_iff_antilipschitz.mp M.inj
  exact ⟨SchwartzMap.compCLMOfAntilipschitz (F := ℂ) ℝ (g := M.u)
    (by fun_prop) hK (g M.base), funext fun y => (hg M.base (M.u y)).symm⟩

variable [MeasurableSpace Y] [BorelSpace Y] {I : Type*}

/-- Evaluate a finite height expansion at zero after applying the multiplier. -/
def atZero (s : Finset I) (c : I → ℂ) (F : I → Y → ℂ) (a : V → ℂ) : ℂ :=
  ∑ i ∈ s, c i * ∫ y, F i (-y) * 𝓕 (M.restriction a) y

theorem atZero_eq (s : Finset I) (c : I → ℂ) (F : I → Y → ℂ) (D : 𝓢(Y, ℂ))
    (hD : ∀ β : 𝓢(Y, ℂ), ∑ i ∈ s, c i * ∫ y, F i (-y) * 𝓕 β y = ∫ y, D y * β y)
    {a : V → ℂ} {N : ℝ} (ha : BoundedTest ρ N a) :
    M.atZero s c F a = ∫ y, D y * M.restriction a y := by
  obtain ⟨β, hβ⟩ := M.schwartz ha
  rw [atZero, ← hβ]
  exact hD β

variable [Finite W] [Nontrivial Y] {x : HermitianStrip ρ r} (A : Selection x k)

theorem integral_limit {D : Y → ℂ} (hD : Integrable D) :
    Tendsto (fun n => ∫ y, D y * M.restriction (A.power n) y) atTop (𝓝 0) := by
  have hm : AEStronglyMeasurable (M.restriction A.a) volume := by
    obtain ⟨β, hβ⟩ := M.schwartz A.test
    rw [← hβ]
    exact β.continuous.aestronglyMeasurable
  have hae : ∀ᵐ y ∂volume, ¬ ∃ w : W, w • M.point y = x := by
    simpa only [ae_iff, not_not] using (M.finite x).measure_zero volume
  apply (integral_mul_pow_tendsto_zero hD hm (hae.mono fun y hy => A.lt (M.point y) hy)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [restriction, A.scalar n hn]

/-- Apply the Fourier density formula to the selected powers. -/
theorem atZero_limit (s : Finset I) (c : I → ℂ) (F : I → Y → ℂ)
    (hD : ∃ D : 𝓢(Y, ℂ), ∀ β : 𝓢(Y, ℂ),
      ∑ i ∈ s, c i * ∫ y, F i (-y) * 𝓕 β y = ∫ y, D y * β y) :
    Tendsto (fun n => M.atZero s c F (A.power n)) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hD
  apply (M.integral_limit A D.integrable).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (M.atZero_eq s c F D hD (A.bounded n hn)).symm

theorem lattice_limit {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : J → Submodule ℤ E} [∀ j, DiscreteTopology (L j)]
    (s : Finset I) (t : Finset J) (c : I → ℂ) (P : J → E →L[ℝ] E) (v : Y →ₗᵢ[ℝ] E)
    (g : I → J → 𝓢(E, ℂ)) (b : I → ∀ j, L j → ℂ) (hb : ∀ i ∈ s, ∀ j, Rapid (b i j)) :
    Tendsto (fun n => M.atZero s c
      (fun i y => ∑ j ∈ t, ∑' z : L j, b i j z * g i j (v y - P j z)) (A.power n))
      atTop (𝓝 0) :=
  M.atZero_limit A s c _ (exists_heightDensity_of_lattice s t c P v g b hb)

end LeviFamily

section Sum

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Finite W]
  {x : HermitianStrip ρ r} (A : Selection x k) {J : Type*}
  {Y : J → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  [∀ j, Nontrivial (Y j)] {I : J → Type*}

/-- A finite collection of height expansions may use different twisting
spaces and different indexing sets. The same powers work for all of them. -/
theorem Selection.levi_sum (s : Finset J) (M : ∀ j, LeviFamily ρ r (Y j))
    (t : ∀ j, Finset (I j)) (c : ∀ j, I j → ℂ) (F : ∀ j, I j → Y j → ℂ)
    (hF : ∀ j ∈ s, ∀ i ∈ t j, ∃ f : 𝓢(Y j, ℂ), ∀ y, f y = F j i y) :
    Tendsto (fun n => ∑ j ∈ s, (M j).atZero (t j) (c j) (F j) (A.power n)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum s fun j hj =>
    (M j).atZero_limit A (t j) (c j) (F j) (exists_heightDensity _ _ _ (hF j hj))
  simpa only [Finset.sum_const_zero] using h

/-- Any expression approximated by these proper Levi terms with the
multiplier estimate at the chosen cutoff vanishes in the limit. -/
theorem Selection.vanish (hk : 0 < k) {R C : ℝ} (hR : A.cutoff ≤ R)
    (s : Finset J) (M : ∀ j, LeviFamily ρ r (Y j))
    (t : ∀ j, Finset (I j)) (c : ∀ j, I j → ℂ) (F : ∀ j, I j → Y j → ℂ)
    (hF : ∀ j ∈ s, ∀ i ∈ t j, ∃ f : 𝓢(Y j, ℂ), ∀ y, f y = F j i y)
    (B : (V → ℂ) → ℂ)
    (hest : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ U) →
      ‖B g - ∑ j ∈ s, (M j).atZero (t j) (c j) (F j) g‖ ≤ C * Real.exp (k * N) * U) :
    Tendsto (fun n => B (A.power n)) atTop (𝓝 0) := by
  have herr := A.error hk hR
    (fun g => B g - ∑ j ∈ s, (M j).atZero (t j) (c j) (F j) g) hest
  simpa only [sub_add_cancel, zero_add] using herr.add (A.levi_sum s M t c F hF)

end Sum
end Langlands.Stabilization.Ordinary.Spectral.Multiplier
