import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Meromorphic continuation of exponentially twisted integrals

Let `E` be a real vector space and let `J(ω) = ∑_j ∫ f_j(x) e^{ω(H_j(x))} dμ_j(x)` be a finite sum
of integrals depending on `ω ∈ Hom_ℝ(E, ℂ)`. The set `C` of `ω` at which all of the integrals
converge absolutely is convex in every complex linear coordinate system, and `J` is holomorphic
on every subset of `C` that is open in coordinates. This is the abstract setting of the
`ω`-twisted integrals of Jacquet–Lapid–Rogawski and of Lapid 2011, §5.2 (p.320).

For any complex vector space `X`, a function `J : X → ℂ` and a set `C ⊆ X` with these two
properties (`IsConvexHolomorphicOn`), a value of the meromorphic continuation of `J` from `C`
at `ω₀` (`HasContinuationValue`) is given by a function `I` meromorphic in linear coordinates
with a domain of holomorphy `U ∋ ω₀` that agrees with `J` on a nonempty set `W ⊆ C` open in
coordinates. The module proves:

* `IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`: such an `I` agrees with `J` on
  `U ∩ W'` for every set `W' ⊆ C` open in coordinates (identity theorem on the convex interior
  of `C`);
* `IsConvexHolomorphicOn.eq_of_continuations` and `HasContinuationValue.unique`: two
  continuations agree where both are holomorphic, and the value at a point is unique;
* `isOpen_preimage_setOf_hasContinuationValue` and
  `isHolomorphicInCoordinatesOn_of_hasContinuationValue`: the set of points with a value is open
  in coordinates and the value is holomorphic on it;
* `hasContinuationValue_sum`: values of finitely many functions combine linearly, given a common
  nonempty set open in coordinates inside all convergence sets;
* `isConvexHolomorphicOn_sum_integral_mul_cexp`: the twisted integrals `J` above, with their
  convergence set, satisfy `IsConvexHolomorphicOn` when every complex-valued real linear form of
  each `H_j` is almost everywhere strongly measurable.

The holomorphy in coordinates rests on `differentiableOn_integral_mul_cexp_pairing`:
`z ↦ ∫ f(x) e^{∑_k c_k(x) z_k} dμ(x)` is complex differentiable on every open set of `ℂⁿ` on which
the integrals converge absolutely, by differentiation under the integral sign. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open Set Filter Topology Metric MeasureTheory
open scoped Manifold

/-! ### Differentiation under the integral sign in `ℂⁿ` -/

section Flat

variable {n : ℕ}

/-- The pairing `(c, z) ↦ ∑_k c_k z_k` on `ℂⁿ`, as a continuous linear map from `c` to the
continuous linear forms in `z`. -/
def pairingCLM (n : ℕ) : (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) →L[ℂ] ℂ) :=
  ∑ k : Fin n, (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ).smulRight
    (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)

theorem pairingCLM_apply (c z : Fin n → ℂ) : pairingCLM n c z = ∑ k, c k * z k := by
  simp [pairingCLM]

/-- The test directions `0` and `w e_k` for `w ∈ {1, -1, i, -i}` and the standard basis vectors
`e_k` of `ℂⁿ`. -/
def unitDirections (n : ℕ) : Finset (Fin n → ℂ) :=
  insert 0 (Finset.univ.image fun p : Fin n × Fin 4 =>
    (![1, -1, Complex.I, -Complex.I] p.2) • (Pi.single p.1 1 : Fin n → ℂ))

theorem norm_le_one_of_mem_unitDirections {u : Fin n → ℂ} (hu : u ∈ unitDirections n) :
    ‖u‖ ≤ 1 := by
  rcases Finset.mem_insert.mp hu with rfl | hu
  · simp
  obtain ⟨⟨k, j⟩, -, rfl⟩ := Finset.mem_image.mp hu
  rw [norm_smul, Pi.norm_single, norm_one, mul_one]
  fin_cases j <;> simp

/-- Every `c ∈ ℂⁿ` has a test direction `u` with `‖c‖ ≤ 2 Re ⟨c, u⟩`. -/
theorem exists_mem_unitDirections_norm_le (c : Fin n → ℂ) :
    ∃ u ∈ unitDirections n, ‖c‖ ≤ 2 * (pairingCLM n c u).re := by
  obtain ⟨u, hu, hmax⟩ := (unitDirections n).exists_max_image
    (fun u => (pairingCLM n c u).re) ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨u, hu, ?_⟩
  have h0 : 0 ≤ (pairingCLM n c u).re := by
    simpa using hmax 0 (Finset.mem_insert_self _ _)
  have hdir : ∀ (k : Fin n) (j : Fin 4),
      (c k * ![1, -1, Complex.I, -Complex.I] j).re ≤ (pairingCLM n c u).re := by
    intro k j
    have hmem : (![1, -1, Complex.I, -Complex.I] j) • (Pi.single k 1 : Fin n → ℂ) ∈
        unitDirections n :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩)
    have := hmax _ hmem
    have hval : pairingCLM n c ((![1, -1, Complex.I, -Complex.I] j) •
        (Pi.single k 1 : Fin n → ℂ)) = c k * ![1, -1, Complex.I, -Complex.I] j := by
      rw [pairingCLM_apply]
      simp [Pi.single_apply]
    rwa [hval] at this
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun k => ?_
  have h1 := hdir k 0
  have h2 := hdir k 1
  have h3 := hdir k 2
  have h4 := hdir k 3
  simp at h1 h2 h3 h4
  have hre : |(c k).re| ≤ (pairingCLM n c u).re := abs_le.mpr ⟨by linarith, h1⟩
  have him : |(c k).im| ≤ (pairingCLM n c u).re := abs_le.mpr ⟨by linarith, h4⟩
  calc ‖c k‖ ≤ |(c k).re| + |(c k).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * (pairingCLM n c u).re := by linarith

/-- The domination estimate: for `‖z - z₀‖ ≤ r`, `‖c‖ e^{Re ⟨c, z⟩}` is at most `δ⁻¹` times the
sum of `e^{Re ⟨c, z₀ + ρ u⟩}` over the test directions `u`, when `2 (δ + ‖pairing‖ r) ≤ ρ`. -/
theorem norm_mul_exp_re_pairing_le (c z z₀ : Fin n → ℂ) {ρ δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 ≤ r) (hz : ‖z - z₀‖ ≤ r) (hρ : 2 * (δ + ‖pairingCLM n‖ * r) ≤ ρ) :
    ‖c‖ * Real.exp (pairingCLM n c z).re ≤
      δ⁻¹ * ∑ u ∈ unitDirections n, Real.exp (pairingCLM n c (z₀ + (ρ : ℂ) • u)).re := by
  obtain ⟨u, hu, hcu⟩ := exists_mem_unitDirections_norm_le c
  have hA0 : 0 ≤ ‖pairingCLM n‖ := ContinuousLinearMap.opNorm_nonneg _
  set A := ‖pairingCLM n‖ with hA
  set a := (pairingCLM n c z₀).re with ha
  set m := (pairingCLM n c u).re with hm
  have hm0 : 0 ≤ m := by have := norm_nonneg c; linarith
  -- the exponent at `z`
  have hz' : (pairingCLM n c z).re ≤ a + A * r * ‖c‖ := by
    have hsplit : pairingCLM n c z = pairingCLM n c z₀ + pairingCLM n c (z - z₀) := by
      rw [← map_add, add_sub_cancel]
    have h1 : (pairingCLM n c (z - z₀)).re ≤ ‖pairingCLM n c (z - z₀)‖ := Complex.re_le_norm _
    have h2 : ‖pairingCLM n c (z - z₀)‖ ≤ ‖pairingCLM n c‖ * ‖z - z₀‖ :=
      (pairingCLM n c).le_opNorm _
    have h3 : ‖pairingCLM n c‖ ≤ A * ‖c‖ := (pairingCLM n).le_opNorm c
    have h4 : ‖pairingCLM n c‖ * ‖z - z₀‖ ≤ A * ‖c‖ * r :=
      mul_le_mul h3 hz (norm_nonneg _) (by positivity)
    rw [hsplit, Complex.add_re]
    nlinarith
  -- `‖c‖ ≤ δ⁻¹ e^{δ ‖c‖}`
  have hcexp : ‖c‖ ≤ δ⁻¹ * Real.exp (δ * ‖c‖) := by
    have := Real.add_one_le_exp (δ * ‖c‖)
    rw [le_inv_mul_iff₀ hδ]
    linarith
  have hfinal : a + (δ + A * r) * ‖c‖ ≤ (pairingCLM n c (z₀ + (ρ : ℂ) • u)).re := by
    rw [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    have : (δ + A * r) * ‖c‖ ≤ (δ + A * r) * (2 * m) :=
      mul_le_mul_of_nonneg_left hcu (by positivity)
    nlinarith
  calc ‖c‖ * Real.exp (pairingCLM n c z).re
      ≤ δ⁻¹ * Real.exp (δ * ‖c‖) * Real.exp (a + A * r * ‖c‖) :=
        mul_le_mul hcexp (Real.exp_le_exp.mpr hz') (Real.exp_pos _).le (by positivity)
    _ = δ⁻¹ * Real.exp (a + (δ + A * r) * ‖c‖) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ δ⁻¹ * Real.exp (pairingCLM n c (z₀ + (ρ : ℂ) • u)).re :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfinal) (by positivity)
    _ ≤ δ⁻¹ * ∑ u ∈ unitDirections n, Real.exp (pairingCLM n c (z₀ + (ρ : ℂ) • u)).re :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun u => Real.exp (pairingCLM n c (z₀ + (ρ : ℂ) • u)).re)
            (fun _ _ => (Real.exp_pos _).le) hu) (by positivity)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Holomorphy of exponentially twisted integrals in `ℂⁿ`.** If `c : α → ℂⁿ` is almost
everywhere strongly measurable and `f(x) e^{∑_k c_k(x) z_k}` is integrable for every `z` in an
open set `O`, then `z ↦ ∫ f(x) e^{∑_k c_k(x) z_k} dμ(x)` is complex differentiable on `O`. -/
theorem differentiableOn_integral_mul_cexp_pairing (f : α → ℂ) (c : α → Fin n → ℂ)
    (hc : AEStronglyMeasurable c μ) {O : Set (Fin n → ℂ)} (hO : IsOpen O)
    (hint : ∀ z ∈ O, Integrable (fun x => f x * Complex.exp (pairingCLM n (c x) z)) μ) :
    DifferentiableOn ℂ (fun z => ∫ x, f x * Complex.exp (pairingCLM n (c x) z) ∂μ) O := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z₀ hz₀
  set ρ : ℝ := ε / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hcl : closedBall z₀ ρ ⊆ O := (closedBall_subset_ball (by linarith)).trans hball
  have hA0 : 0 ≤ ‖pairingCLM n‖ := ContinuousLinearMap.opNorm_nonneg _
  set A : ℝ := ‖pairingCLM n‖ with hA
  set δ : ℝ := ρ / 4 with hδdef
  set r : ℝ := ρ / (4 * (A + 1)) with hrdef
  have hδ : 0 < δ := by positivity
  have hr : 0 < r := by positivity
  have hkey : 2 * (δ + A * r) ≤ ρ := by
    have h1 : A * r ≤ ρ / 4 := by
      rw [hrdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hdir : ∀ u ∈ unitDirections n, z₀ + (ρ : ℂ) • u ∈ O := fun u hu => hcl (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (norm_le_one_of_mem_unitDirections hu))
  let F : (Fin n → ℂ) → α → ℂ := fun z x => f x * Complex.exp (pairingCLM n (c x) z)
  let F' : (Fin n → ℂ) → α → ((Fin n → ℂ) →L[ℂ] ℂ) := fun z x => F z x • pairingCLM n (c x)
  let bound : α → ℝ := fun x => A * δ⁻¹ * ∑ u ∈ unitDirections n, ‖F (z₀ + (ρ : ℂ) • u) x‖
  have hnormF : ∀ z x, ‖F z x‖ = ‖f x‖ * Real.exp (pairingCLM n (c x) z).re := by
    intro z x
    simp only [F, norm_mul, Complex.norm_exp]
  have hderiv : ∀ x z, HasFDerivAt (fun z => F z x) (F' z x) z := by
    intro x z
    have h1 := ((pairingCLM n (c x)).hasFDerivAt (x := z)).cexp
    have h2 := h1.const_mul (f x)
    convert h2 using 1
    simp only [F', F, smul_smul]
  have hbound : ∀ x, ∀ z ∈ ball z₀ r, ‖F' z x‖ ≤ bound x := by
    intro x z hz
    have hz' : ‖z - z₀‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le
    have hest := norm_mul_exp_re_pairing_le (c x) z z₀ hδ hr.le hz' hkey
    have hc : ‖pairingCLM n (c x)‖ ≤ A * ‖c x‖ := (pairingCLM n).le_opNorm (c x)
    simp only [F', bound, norm_smul, hnormF]
    calc ‖f x‖ * Real.exp (pairingCLM n (c x) z).re * ‖pairingCLM n (c x)‖
        ≤ ‖f x‖ * Real.exp (pairingCLM n (c x) z).re * (A * ‖c x‖) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = A * ‖f x‖ * (‖c x‖ * Real.exp (pairingCLM n (c x) z).re) := by ring
      _ ≤ A * ‖f x‖ * (δ⁻¹ * ∑ u ∈ unitDirections n,
            Real.exp (pairingCLM n (c x) (z₀ + (ρ : ℂ) • u)).re) :=
          mul_le_mul_of_nonneg_left hest (by positivity)
      _ = A * δ⁻¹ * ∑ u ∈ unitDirections n,
            ‖f x‖ * Real.exp (pairingCLM n (c x) (z₀ + (ρ : ℂ) • u)).re := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
  have hFd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F) (F' := F')
    (x₀ := z₀) (bound := bound) (ball_mem_nhds z₀ hr)
    (Filter.eventually_of_mem (hO.mem_nhds hz₀) fun z hz => (hint z hz).aestronglyMeasurable)
    (hint z₀ hz₀)
    ((hint z₀ hz₀).aestronglyMeasurable.smul
      ((pairingCLM n).continuous.comp_aestronglyMeasurable hc))
    (Filter.Eventually.of_forall fun x z hz => hbound x z hz)
    ((integrable_finsetSum _ fun u hu => (hint _ (hdir u hu)).norm).const_mul _)
    (Filter.Eventually.of_forall fun x z _ => hderiv x z)
  exact hFd.differentiableAt.differentiableWithinAt

end Flat

/-! ### Continuation from a convex region of holomorphy -/

section Abstract

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- For every complex linear isomorphism `e : ℂⁿ ≃ X`, the set `e ⁻¹' C` is convex and
`J ∘ e` is complex differentiable on its interior. -/
def IsConvexHolomorphicOn (J : X → ℂ) (C : Set X) : Prop :=
  ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), Convex ℝ (e ⁻¹' C) ∧
    DifferentiableOn ℂ (J ∘ e) (interior (e ⁻¹' C))

/-- `v` is the value at `ω₀` of the meromorphic continuation of `J` from `C`: some function `I`,
meromorphic in linear coordinates with a domain of holomorphy `U` containing `ω₀`, agrees with
`J` on a nonempty set `W ⊆ C` open in linear coordinates, and `I ω₀ = v`. -/
def HasContinuationValue (J : X → ℂ) (C : Set X) (ω₀ : X) (v : ℂ) : Prop :=
  ∃ (I : X → ℂ) (U W : Set X), IsMeromorphicInCoordinatesOn I U ∧ ω₀ ∈ U ∧ I ω₀ = v ∧
    (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) ∧ W.Nonempty ∧
    ∀ ω ∈ W, ω ∈ C ∧ I ω = J ω

/-- Holomorphy on the interior of a convex region follows from agreement on the region. -/
theorem IsConvexHolomorphicOn.congr {J J' : X → ℂ} {C : Set X} (hJ : IsConvexHolomorphicOn J C)
    (heq : EqOn J' J C) : IsConvexHolomorphicOn J' C := fun n e =>
  ⟨(hJ n e).1, (hJ n e).2.congr fun _ hz => heq (mem_preimage.mp (interior_subset hz))⟩

/-- Continuation values only depend on the values on the region. -/
theorem HasContinuationValue.congr {J J' : X → ℂ} {C : Set X} {ω₀ : X} {v : ℂ}
    (h : HasContinuationValue J C ω₀ v) (heq : EqOn J' J C) : HasContinuationValue J' C ω₀ v := by
  obtain ⟨I, U, W, hI, hω₀, hv, hWo, hWne, hW⟩ := h
  exact ⟨I, U, W, hI, hω₀, hv, hWo, hWne, fun ω hω => ⟨(hW ω hω).1,
    (hW ω hω).2.trans (heq (hW ω hω).1).symm⟩⟩

/-- A continuation `I`, holomorphic on `U`, of `J` from `W` has the value `I ω` at every
`ω ∈ U`. -/
theorem hasContinuationValue_of_mem {J : X → ℂ} {C : Set X} {I : X → ℂ} {U W : Set X}
    (hI : IsMeromorphicInCoordinatesOn I U)
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ω ∈ C ∧ I ω = J ω) {ω : X} (hω : ω ∈ U) :
    HasContinuationValue J C ω (I ω) :=
  ⟨I, U, W, hI, hω, rfl, hWo, hWne, hW⟩

/-- **Agreement on coordinate-open subsets of the convergence region.** If `I` is meromorphic
in coordinates with domain of holomorphy `U` and agrees with `J` on a nonempty set `W ⊆ C` open
in coordinates, then `I = J` on `U ∩ W'` for every set `W' ⊆ C` open in coordinates. The proof
is the identity theorem on the connected open set `interior (e ⁻¹' C)` of `ℂⁿ`, where `J ∘ e`
is holomorphic and `I ∘ e` has local denominators. -/
theorem IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn {J : X → ℂ} {C : Set X}
    (hJ : IsConvexHolomorphicOn J C) {I : X → ℂ} {U W : Set X}
    (hI : IsMeromorphicInCoordinatesOn I U)
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ω ∈ C ∧ I ω = J ω) {W' : Set X}
    (hW'o : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W')) (hW'C : W' ⊆ C) :
    ∀ ω ∈ U, ω ∈ W' → I ω = J ω := by
  have : FiniteDimensional ℂ X := hI.1
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  obtain ⟨hconv, hdiff⟩ := hJ _ e
  obtain ⟨hUo, hUd, hId, hloc⟩ := isMeromorphicOn_iff.mp (hI.2 _ e)
  have hΩc : IsPreconnected (interior (e ⁻¹' C)) := hconv.interior.isPreconnected
  have hWΩ : e ⁻¹' W ⊆ interior (e ⁻¹' C) :=
    interior_maximal (fun z hz => (hW _ hz).1) (hWo _ e)
  have hW'Ω : e ⁻¹' W' ⊆ interior (e ⁻¹' C) :=
    interior_maximal (preimage_mono hW'C) (hW'o _ e)
  obtain ⟨ω₁, hω₁⟩ := hWne
  have ht₀ : e.symm ω₁ ∈ e ⁻¹' W := by simpa using hω₁
  have key := eq_of_hasLocalDenominators (Ω := interior (e ⁻¹' C)) (D₁ := e ⁻¹' U)
    (D₂ := interior (e ⁻¹' C)) (Φ₁ := I ∘ e) (Φ₂ := J ∘ e) isOpen_interior hΩc hUo
    isOpen_interior (fun t _ => hUd t) subset_closure hId.continuousOn hdiff.continuousOn
    (fun t _ => by
      obtain ⟨W₀, hW₀o, hW₀c, htW₀, g, h, hg, hne, hh, heq⟩ := hloc t
      exact ⟨W₀, hW₀o, hW₀c.isPreconnected, htW₀, g, h, hg, hne, hh, heq⟩)
    (fun t ht => ⟨interior (e ⁻¹' C), isOpen_interior, hΩc, ht, fun _ => 1, J ∘ e,
      differentiableOn_const 1, ⟨t, ht, one_ne_zero⟩, hdiff, fun s _ => one_mul _⟩)
    (hWΩ ht₀) (Filter.eventually_of_mem ((hWo _ e).mem_nhds ht₀) fun s hs _ _ => (hW _ hs).2)
  intro ω hωU hωW'
  have hs : e.symm ω ∈ e ⁻¹' W' := by simpa using hωW'
  simpa using key (e.symm ω) (hW'Ω hs) (by simpa using hωU) (hW'Ω hs)

/-- **Uniqueness of continuations.** Two continuations of `J` from `C` (in the sense of
`HasContinuationValue`) agree wherever both are holomorphic. -/
theorem IsConvexHolomorphicOn.eq_of_continuations {J : X → ℂ} {C : Set X}
    (hJ : IsConvexHolomorphicOn J C) {I₁ I₂ : X → ℂ} {U₁ U₂ W₁ W₂ : Set X}
    (hI₁ : IsMeromorphicInCoordinatesOn I₁ U₁)
    (hW₁o : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W₁)) (hW₁ne : W₁.Nonempty)
    (hW₁ : ∀ ω ∈ W₁, ω ∈ C ∧ I₁ ω = J ω) (hI₂ : IsMeromorphicInCoordinatesOn I₂ U₂)
    (hW₂o : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W₂)) (hW₂ne : W₂.Nonempty)
    (hW₂ : ∀ ω ∈ W₂, ω ∈ C ∧ I₂ ω = J ω) :
    ∀ ω ∈ U₁, ω ∈ U₂ → I₁ ω = I₂ ω := by
  have : FiniteDimensional ℂ X := hI₁.1
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  have h₁ := hJ.eq_of_isMeromorphicInCoordinatesOn hI₁ hW₁o hW₁ne hW₁ hW₂o
    fun ω hω => (hW₂ ω hω).1
  obtain ⟨ω₂, hω₂⟩ := hW₂ne
  have key := IsMeromorphicOn.eq_of_eqOn_isOpen (hI₁.2 _ e) (hI₂.2 _ e) (hW₂o _ e)
    ⟨e.symm ω₂, by simpa using hω₂⟩ fun s hs hs₁ _ => by
      simp only [Function.comp_apply]
      rw [h₁ _ hs₁ hs, (hW₂ _ hs).2]
  intro ω hω₁ hω₂
  simpa using key (e.symm ω) (by simpa using hω₁) (by simpa using hω₂)

/-- **Uniqueness of the continuation value.** -/
theorem HasContinuationValue.unique {J : X → ℂ} {C : Set X} (hJ : IsConvexHolomorphicOn J C)
    {ω₀ : X} {v₁ v₂ : ℂ} (h₁ : HasContinuationValue J C ω₀ v₁)
    (h₂ : HasContinuationValue J C ω₀ v₂) : v₁ = v₂ := by
  obtain ⟨I₁, U₁, W₁, hI₁, hω₁, rfl, hW₁o, hW₁ne, hW₁⟩ := h₁
  obtain ⟨I₂, U₂, W₂, hI₂, hω₂, rfl, hW₂o, hW₂ne, hW₂⟩ := h₂
  exact hJ.eq_of_continuations hI₁ hW₁o hW₁ne hW₁ hI₂ hW₂o hW₂ne hW₂ ω₀ hω₁ hω₂

/-- **Extending a meromorphic function by a holomorphic one.** Let `f` be meromorphic on `ℂⁿ` with
domain of holomorphy `U`, and let `f'` agree with `f` on `U` and be holomorphic on an open set `O`.
Then `f'` is meromorphic with domain of holomorphy `U ∪ O`: the local denominators of `f` serve
for `f'`, since `g f' = h` holds on the dense subset `U ∩ O ∩ W` of `O ∩ W` and both sides are
continuous there. -/
theorem isMeromorphicOn_union_of_differentiableOn {n : ℕ} {f f' : (Fin n → ℂ) → ℂ}
    {U O : Set (Fin n → ℂ)} (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f U) (hO : IsOpen O)
    (hf'O : DifferentiableOn ℂ f' O) (heq : EqOn f' f U) :
    IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f' (U ∪ O) := by
  obtain ⟨hUo, hUd, hfd, hloc⟩ := isMeromorphicOn_iff.mp hf
  refine isMeromorphicOn_iff.mpr ⟨hUo.union hO, hUd.mono subset_union_left, ?_, fun s₀ => ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · exact ((hfd.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds hz) heq)).differentiableWithinAt
    · exact (hf'O.differentiableAt (hO.mem_nhds hz)).differentiableWithinAt
  · obtain ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, hgh⟩ := hloc s₀
    refine ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, ?_⟩
    have hOW : EqOn (fun s => g s * f' s) h (O ∩ W) := by
      refine EqOn.of_subset_closure (s := (O ∩ W) ∩ U) (fun s hs => ?_) ?_
        (hh.mono inter_subset_right).continuousOn inter_subset_left
        (hUd.open_subset_closure_inter (hO.inter hWo))
      · rw [heq hs.2]
        exact hgh s ⟨hs.2, hs.1.2⟩
      · exact ((hg.mono inter_subset_right).mul (hf'O.mono inter_subset_left)).continuousOn
    rintro s ⟨hs | hs, hsW'⟩
    · rw [heq hs]
      exact hgh s ⟨hs, hsW'⟩
    · exact hOW ⟨hs, hsW'⟩

/-- **Extending a function meromorphic in coordinates by a holomorphic one.** If `I` is
meromorphic in coordinates with domain `U`, `I'` agrees with `I` on `U`, and `I'` is holomorphic
in coordinates on a set `O` open in coordinates, then `I'` is meromorphic in coordinates with
domain `U ∪ O`. -/
theorem IsMeromorphicInCoordinatesOn.union_of_differentiableOn {I I' : X → ℂ} {U O : Set X}
    (hI : IsMeromorphicInCoordinatesOn I U)
    (hO : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' O))
    (hI'O : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), DifferentiableOn ℂ (I' ∘ e) (e ⁻¹' O))
    (heq : EqOn I' I U) : IsMeromorphicInCoordinatesOn I' (U ∪ O) :=
  ⟨hI.1, fun n e => by
    rw [preimage_union]
    exact isMeromorphicOn_union_of_differentiableOn (hI.2 n e) (hO n e) (hI'O n e)
      fun z hz => heq hz⟩

/-- **Continuation values on coordinate-open subsets of the convergence region.** Suppose
`IsConvexHolomorphicOn J C` and that the continuation from `C` has a value at some point.
Then every point `ω₀` of a set `W ⊆ C` open in coordinates has the continuation value `J ω₀`.
Glue `J` on `W` to the given continuation `I` elsewhere using
`IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn` for agreement on the overlap. -/
theorem HasContinuationValue.of_mem_isOpen {J : X → ℂ} {C : Set X}
    (hJ : IsConvexHolomorphicOn J C) {ω₁ : X} {v₁ : ℂ} (h₁ : HasContinuationValue J C ω₁ v₁)
    {W : Set X} (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) (hWC : W ⊆ C)
    {ω₀ : X} (hω₀ : ω₀ ∈ W) : HasContinuationValue J C ω₀ (J ω₀) := by
  classical
  obtain ⟨I, U, W₁, hI, -, -, hW₁o, hW₁ne, hW₁⟩ := h₁
  have hIJ := hJ.eq_of_isMeromorphicInCoordinatesOn hI hW₁o hW₁ne hW₁ hWo hWC
  let I' : X → ℂ := W.piecewise J I
  have hI'W : EqOn I' J W := fun ω hω => piecewise_eq_of_mem _ _ _ hω
  have heq : EqOn I' I U := fun ω hω => by
    by_cases hωW : ω ∈ W
    · rw [hI'W hωW]
      exact (hIJ ω hω hωW).symm
    · exact piecewise_eq_of_notMem _ _ _ hωW
  have hdiff : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), DifferentiableOn ℂ (I' ∘ e) (e ⁻¹' W) :=
    fun n e => ((hJ n e).2.mono (interior_maximal (preimage_mono hWC) (hWo n e))).congr
      fun z hz => hI'W hz
  exact ⟨I', U ∪ W, W, hI.union_of_differentiableOn hWo hdiff heq, Or.inr hω₀, hI'W hω₀, hWo,
    ⟨ω₀, hω₀⟩, fun ω hω => ⟨hWC hω, hI'W hω⟩⟩

/-- The function choosing a continuation value where one exists (and `0` elsewhere) takes the
continuation value. Stated for any predicate `P` equivalent to `HasContinuationValue J C`. -/
theorem choose_eq_of_hasContinuationValue {J : X → ℂ} {C : Set X}
    (hJ : IsConvexHolomorphicOn J C) {P : X → ℂ → Prop}
    (hP : ∀ ω v, P ω v ↔ HasContinuationValue J C ω v) {ω₀ : X} [Decidable (∃ v, P ω₀ v)]
    {v : ℂ} (h : P ω₀ v) :
    (if h' : ∃ v, P ω₀ v then h'.choose else 0) = v := by
  split_ifs with h'
  · exact HasContinuationValue.unique hJ ((hP _ _).mp h'.choose_spec) ((hP _ _).mp h)
  · exact absurd ⟨v, h⟩ h'

/-- The set of points at which the continuation has a value is open in linear coordinates. -/
theorem isOpen_preimage_setOf_hasContinuationValue (J : X → ℂ) (C : Set X) (n : ℕ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) :
    IsOpen (e ⁻¹' {ω₀ | ∃ v, HasContinuationValue J C ω₀ v}) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨v, I, U, W, hI, hzU, -, hWo, hWne, hW⟩ := hz
  exact ⟨e ⁻¹' U, fun z' hz' => ⟨I (e z'), hasContinuationValue_of_mem hI hWo hWne hW hz'⟩,
    (hI.2 n e).1, hzU⟩

/-- **Holomorphy of the continuation value.** Any function `R` taking the continuation value
wherever there is one is holomorphic in linear coordinates on the set of such points. -/
theorem isHolomorphicInCoordinatesOn_of_hasContinuationValue [FiniteDimensional ℂ X]
    {J : X → ℂ} {C : Set X} {R : X → ℂ}
    (hR : ∀ ω₀ v, HasContinuationValue J C ω₀ v → R ω₀ = v) :
    IsHolomorphicInCoordinatesOn R {ω₀ | ∃ v, HasContinuationValue J C ω₀ v} := by
  refine ⟨inferInstance, fun n e => ?_⟩
  rw [isHolomorphicOn_iff_differentiableOn_scalar]
  intro z hz
  obtain ⟨v, I, U, W, hI, hzU, -, hWo, hWne, hW⟩ := hz
  obtain ⟨hUo, -, hId, -⟩ := isMeromorphicOn_iff.mp (hI.2 n e)
  have hRI : ∀ z' ∈ e ⁻¹' U, (R ∘ e) z' = (I ∘ e) z' := fun z' hz' =>
    hR _ _ (hasContinuationValue_of_mem hI hWo hWne hW hz')
  have hd : DifferentiableAt ℂ (I ∘ e) z := hId.differentiableAt (hUo.mem_nhds hzU)
  exact (hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hUo.mem_nhds hzU) hRI)).differentiableWithinAt

/-- **Linear combinations of continuation values.** For `k ∈ s`, assume
`IsConvexHolomorphicOn (J k) (C k)` and a continuation value `v k` at `ω₀`.
If `J' = ∑ d_k J_k` on a nonempty set `W ⊆ C'` open in coordinates and contained in every
`C k`, then `∑ d_k v_k` is the continuation value of `J'` from `C'` at `ω₀`. -/
theorem hasContinuationValue_sum [FiniteDimensional ℂ X] {ι : Type*} (s : Finset ι)
    {J : ι → X → ℂ} {C : ι → Set X} (hJ : ∀ k ∈ s, IsConvexHolomorphicOn (J k) (C k))
    (d : ι → ℂ) {ω₀ : X} {v : ι → ℂ}
    (hv : ∀ k ∈ s, HasContinuationValue (J k) (C k) ω₀ (v k)) {J' : X → ℂ} {C' W : Set X}
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) (hWne : W.Nonempty)
    (hWC : ∀ ω ∈ W, ∀ k ∈ s, ω ∈ C k) (hWC' : W ⊆ C')
    (hJ' : ∀ ω ∈ W, J' ω = ∑ k ∈ s, d k * J k ω) :
    HasContinuationValue J' C' ω₀ (∑ k ∈ s, d k * v k) := by
  classical
  choose! I U W₀ hI hω₀ hIv hW₀o hW₀ne hW₀ using hv
  let U' : Set X := ⋂ k : s, U k
  have hU'd : IsOpenDenseInCoordinates U' :=
    Langlands.Global.isOpenDenseInCoordinates_iInter_of_finite fun k =>
      (hI k k.2).isOpenDenseInCoordinates
  have hU'k : ∀ k ∈ s, U' ⊆ U k := fun k hk => iInter_subset (fun k : s => U k) ⟨k, hk⟩
  have hmer : IsMeromorphicInCoordinatesOn (fun ω => ∑ k ∈ s, I k ω * d k) U' :=
    isMeromorphicInCoordinatesOn_sum' s hU'd fun k hk =>
      ((hI k hk).mono' hU'd (hU'k k hk)).mul_const' hU'd (d k)
  have hW'o : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' (W ∩ U')) := fun n e => by
    rw [preimage_inter]
    exact (hWo n e).inter (hU'd n e).1
  have hW'ne : (W ∩ U').Nonempty := by
    let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
    obtain ⟨ω₁, hω₁⟩ := hWne
    obtain ⟨z, hzW, hzU⟩ := (hU'd _ e).2.inter_open_nonempty (e ⁻¹' W) (hWo _ e)
      ⟨e.symm ω₁, by simpa using hω₁⟩
    exact ⟨e z, hzW, hzU⟩
  refine ⟨fun ω => ∑ k ∈ s, I k ω * d k, U', W ∩ U', hmer,
    mem_iInter.mpr fun k => hω₀ k k.2, ?_, hW'o, hW'ne, fun ω hω => ⟨hWC' hω.1, ?_⟩⟩
  · exact Finset.sum_congr rfl fun k hk => by rw [hIv k hk, mul_comm]
  · rw [hJ' ω hω.1]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hJ k hk).eq_of_isMeromorphicInCoordinatesOn (hI k hk) (hW₀o k hk) (hW₀ne k hk)
      (hW₀ k hk) hWo (fun ω hω => hWC ω hω k hk) ω (hU'k k hk hω.2) hω.1, mul_comm]

/-- **Double linear combinations of continuation values.** The version of
`hasContinuationValue_sum` for a family `J a b` indexed by two finite types: if
`J' = ∑_{a,b} d_{ab} J_{ab}` on a nonempty set `W ⊆ C'` open in coordinates and contained in every
`C a b`, then `∑_{a,b} d_{ab} v_{ab}` is the continuation value of `J'` from `C'` at `ω₀`. -/
theorem hasContinuationValue_sum₂ [FiniteDimensional ℂ X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {J : ι → κ → X → ℂ} {C : ι → κ → Set X} (hJ : ∀ a b, IsConvexHolomorphicOn (J a b) (C a b))
    (d : ι → κ → ℂ) {ω₀ : X} {v : ι → κ → ℂ}
    (hv : ∀ a b, HasContinuationValue (J a b) (C a b) ω₀ (v a b)) {J' : X → ℂ} {C' W : Set X}
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W)) (hWne : W.Nonempty)
    (hWC : ∀ ω ∈ W, ∀ a b, ω ∈ C a b) (hWC' : W ⊆ C')
    (hJ' : ∀ ω ∈ W, J' ω = ∑ a, ∑ b, d a b * J a b ω) :
    HasContinuationValue J' C' ω₀ (∑ a, ∑ b, d a b * v a b) := by
  have h := hasContinuationValue_sum (Finset.univ : Finset (ι × κ))
    (J := fun k => J k.1 k.2) (C := fun k => C k.1 k.2) (fun k _ => hJ k.1 k.2)
    (fun k => d k.1 k.2) (v := fun k => v k.1 k.2) (fun k _ => hv k.1 k.2) (J' := J') hWo hWne
    (fun ω hω k _ => hWC ω hω k.1 k.2) hWC' (fun ω hω => by
      rw [hJ' ω hω, ← Finset.univ_product_univ, Finset.sum_product])
  rwa [← Finset.univ_product_univ, Finset.sum_product] at h

end Abstract

/-! ### Twisted integrals over a real vector space -/

section Twisted

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [MeasurableSpace α]
  {μ : Measure α}

/-- `f e^{ω(H)}` is almost everywhere strongly measurable for every `ω` once it is integrable
for one `ω₁`, if every complex-valued real linear form of `H` is. -/
theorem aestronglyMeasurable_mul_cexp_of_integrable {f : α → ℂ} {H : α → E}
    (hH : ∀ ℓ : E →ₗ[ℝ] ℂ, AEStronglyMeasurable (fun x => ℓ (H x)) μ) {ω₁ : E →ₗ[ℝ] ℂ}
    (h₁ : Integrable (fun x => f x * Complex.exp (ω₁ (H x))) μ) (ω : E →ₗ[ℝ] ℂ) :
    AEStronglyMeasurable (fun x => f x * Complex.exp (ω (H x))) μ := by
  refine (h₁.aestronglyMeasurable.mul
    (Complex.continuous_exp.comp_aestronglyMeasurable (hH (ω - ω₁)))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, LinearMap.sub_apply]
  rw [mul_assoc, ← Complex.exp_add, add_sub_cancel]

/-- The value of `ω = e z` at `h`, for linear coordinates `e : ℂⁿ ≃ Hom_ℝ(E, ℂ)`, is the pairing
of `z` with the coordinates `(e(e_k)(h))_k`. -/
theorem linearEquiv_apply_eq_pairingCLM {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (E →ₗ[ℝ] ℂ))
    (z : Fin n → ℂ) (h : E) :
    e z h = pairingCLM n (fun k => e (Pi.single k 1) h) z := by
  rw [pairingCLM_apply]
  conv_lhs => rw [← (Pi.basisFun ℂ (Fin n)).sum_repr z]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Convexity of the region of absolute convergence.** -/
theorem convex_preimage_setOf_integrable_mul_cexp {f : α → ℂ} {H : α → E}
    (hH : ∀ ℓ : E →ₗ[ℝ] ℂ, AEStronglyMeasurable (fun x => ℓ (H x)) μ) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (E →ₗ[ℝ] ℂ)) :
    Convex ℝ (e ⁻¹' {ω | Integrable (fun x => f x * Complex.exp (ω (H x))) μ}) := by
  intro z₁ h₁ z₂ h₂ a b ha hb hab
  simp only [mem_preimage, mem_ofPred_eq] at h₁ h₂ ⊢
  have hval : ∀ h : E, (e (a • z₁ + b • z₂) h).re = a * (e z₁ h).re + b * (e z₂ h).re := by
    intro h
    rw [map_add, LinearMapClass.map_smul_of_tower e a z₁, LinearMapClass.map_smul_of_tower e b z₂,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Complex.add_re,
      Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  refine Integrable.mono' ((h₁.norm.const_mul a).add (h₂.norm.const_mul b))
    (aestronglyMeasurable_mul_cexp_of_integrable hH h₁ _) (Eventually.of_forall fun x => ?_)
  have hc := convexOn_exp.2 (mem_univ (e z₁ (H x)).re) (mem_univ (e z₂ (H x)).re) ha hb hab
  simp only [smul_eq_mul] at hc
  simp only [norm_mul, Complex.norm_exp, hval, Pi.add_apply]
  calc ‖f x‖ * Real.exp (a * (e z₁ (H x)).re + b * (e z₂ (H x)).re)
      ≤ ‖f x‖ * (a * Real.exp (e z₁ (H x)).re + b * Real.exp (e z₂ (H x)).re) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = a * (‖f x‖ * Real.exp (e z₁ (H x)).re) + b * (‖f x‖ * Real.exp (e z₂ (H x)).re) := by
        ring

/-- **Holomorphy of finite sums of exponentially twisted integrals.** Let
`J(ω) = ∑_{j ∈ s} ∫ f_j(x) e^{ω(H_j(x))} dμ_j(x)` for `ω ∈ Hom_ℝ(E, ℂ)`, and let `C` be the set of
`ω` at which all of these integrals converge absolutely. If every complex-valued real linear form
of each `H_j` is almost everywhere strongly measurable, then `C` is convex in linear coordinates
and `J` is holomorphic on its interior: `IsConvexHolomorphicOn J C`. -/
theorem isConvexHolomorphicOn_sum_integral_mul_cexp {ι : Type*} {β : ι → Type*}
    [∀ j, MeasurableSpace (β j)] (ν : ∀ j, Measure (β j)) (s : Finset ι) (f : ∀ j, β j → ℂ)
    (H : ∀ j, β j → E)
    (hH : ∀ j ∈ s, ∀ ℓ : E →ₗ[ℝ] ℂ, AEStronglyMeasurable (fun x => ℓ (H j x)) (ν j)) :
    IsConvexHolomorphicOn
      (fun ω : E →ₗ[ℝ] ℂ => ∑ j ∈ s, ∫ x, f j x * Complex.exp (ω (H j x)) ∂ν j)
      {ω | ∀ j ∈ s, Integrable (fun x => f j x * Complex.exp (ω (H j x))) (ν j)} := by
  intro n e
  have hpre : e ⁻¹' {ω : E →ₗ[ℝ] ℂ | ∀ j ∈ s,
      Integrable (fun x => f j x * Complex.exp (ω (H j x))) (ν j)} =
      ⋂ j ∈ s, e ⁻¹' {ω | Integrable (fun x => f j x * Complex.exp (ω (H j x))) (ν j)} := by
    ext z
    simp
  refine ⟨?_, ?_⟩
  · rw [hpre]
    exact convex_iInter₂ fun j hj => convex_preimage_setOf_integrable_mul_cexp (hH j hj) e
  · have hc : ∀ j ∈ s, AEStronglyMeasurable (fun x => fun k => e (Pi.single k 1) (H j x)) (ν j) :=
      fun j hj => (aemeasurable_pi_iff.mpr fun k =>
        (hH j hj (e (Pi.single k 1))).aemeasurable).aestronglyMeasurable
    have heq : ((fun ω : E →ₗ[ℝ] ℂ => ∑ j ∈ s, ∫ x, f j x * Complex.exp (ω (H j x)) ∂ν j) ∘ e) =
        fun z => ∑ j ∈ s, ∫ x, f j x * Complex.exp
          (pairingCLM n (fun k => e (Pi.single k 1) (H j x)) z) ∂ν j := by
      funext z
      simp only [Function.comp_apply, linearEquiv_apply_eq_pairingCLM e z]
    rw [heq]
    refine DifferentiableOn.fun_sum fun j hj => differentiableOn_integral_mul_cexp_pairing (f j) _
      (hc j hj) isOpen_interior fun z hz => ?_
    have := mem_preimage.mp (interior_subset hz) j hj
    simpa only [linearEquiv_apply_eq_pairingCLM e z] using this

end Twisted

end Langlands.Analysis.Meromorphic
