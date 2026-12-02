import Langlands.Algebra.LocalDivisionLattices
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Lattice
import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.HarmonicAnalysis.Bicharacter.Fourier

/-! # A test function on a local division algebra and its Fourier transform

Let `K` be a nonarchimedean local field of characteristic `0` and `D` a central division algebra
of dimension `n²` over `K`, with its module topology and an additive Haar measure `μ`. For a
nontrivial character `ψ` of `K` the pairing `e(x, y) = ψ(τ(x y))`, with `τ = reducedTraceOf n`,
is a self-dual bicharacter, and `simpleFourier ψ n μ` is its Fourier transform.

For `k : ℕ` and `a ∈ D`, `testFunction K D k a` is `1_{1 + L} - 1_{a + L}` with
`L = lattice K D (k + 1)`. Its integral vanishes and its Fourier transform is a Schwartz–Bruhat
function. When moreover `a ∈ lattice K D 0`, the test function vanishes outside `lattice K D 0`,
so its Fourier transform vanishes at every `y` with `e(y, x) = 1` for all `x ∈ lattice K D 0`, and
it takes the same value at `y u` and at `y` whenever `e(y (u - 1), x) = 1` for all
`x ∈ lattice K D 0`. -/

noncomputable section

open MeasureTheory Topology
open scoped TensorProduct

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.CentralDivision
open Langlands.Global.RankinSelbergGlobal.SchwartzBruhatProof (cosetIndicator)

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

section Trace

variable (K) in
/-- `reducedTraceOf n` as a `K`-linear map on `D`. -/
def reducedTraceLinear (n : ℕ) : D →ₗ[K] K :=
  (n : K)⁻¹ • (LinearMap.trace K D).comp (LinearMap.mul K D)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem reducedTraceLinear_apply (n : ℕ) (x : D) :
    reducedTraceLinear K n x = (reducedTraceOf n x : K) := by
  simp only [reducedTraceLinear, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    reducedTraceOf]
  congr 2

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem reducedTraceOf_add (n : ℕ) (x y : D) :
    (reducedTraceOf n (x + y) : K) = reducedTraceOf n x + reducedTraceOf n y := by
  simp only [← reducedTraceLinear_apply, map_add]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem reducedTraceOf_mul_comm (n : ℕ) (x y : D) :
    (reducedTraceOf n (x * y) : K) = reducedTraceOf n (y * x) := by
  simp only [reducedTraceOf, LinearMap.mulLeft_mul]
  congr 1
  exact LinearMap.trace_mul_comm K _ _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsCentral K D] in
theorem reducedTraceOf_one {n : ℕ} (hn : Module.finrank K D = n ^ 2) :
    (reducedTraceOf n (1 : D) : K) = (n : K)⁻¹ * (n : K) ^ 2 := by
  simp only [reducedTraceOf]
  rw [show LinearMap.mulLeft K (1 : D) = LinearMap.id by ext; simp, LinearMap.trace_id, hn]
  push_cast
  ring

end Trace

section Bicharacter

variable (ψ : UnitaryAdditiveCharacter K) (n : ℕ)

/-- The bicharacter `(x, y) ↦ ψ(τ(x y))` of `D`, `τ = reducedTraceOf n`. -/
def traceBicharacter (x y : D) : ℂ := ψ.complex (reducedTraceOf n (x * y))

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [FiniteDimensional K D]
  [Algebra.IsCentral K D] in
theorem simpleFourier_eq_bicharacterFourier [MeasurableSpace D] (μ : Measure D) (Φ : D → ℂ)
    (y : D) :
    simpleFourier ψ n μ Φ y = bicharacterFourier μ (traceBicharacter ψ n) Φ y := by
  simp only [simpleFourier, bicharacterFourier, traceBicharacter]
  congr 1
  funext x
  ring

variable [TopologicalSpace D] [IsModuleTopology K D]

omit [Algebra.IsCentral K D] in
theorem isSelfDualBicharacter_traceBicharacter [CharZero K] {n : ℕ}
    (hn : Module.finrank K D = n ^ 2) :
    IsSelfDualBicharacter (traceBicharacter (D := D) ψ n) := by
  have hψ1 : ψ.complex ≠ 1 := by
    intro h
    apply ψ.nontrivial
    ext x
    have := congrArg (fun χ : AddChar K ℂ => χ x) h
    simp only [UnitaryAdditiveCharacter.complex_apply, AddChar.one_apply] at this
    exact_mod_cast this
  have hnpos : n ≠ 0 := by
    rintro rfl
    have : Module.finrank K D = 0 := by simpa using hn
    exact absurd this (Module.finrank_pos (R := K) (M := D)).ne'
  have h := isSelfDualBicharacter_of_symm ψ.continuous_complex (fun t => ψ.norm_complex t) hψ1
    ((LinearMap.mul K D).compr₂ (reducedTraceLinear K n))
    (fun x y => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', reducedTraceLinear_apply]
      exact reducedTraceOf_mul_comm n x y)
    (fun y hy => by
      by_contra hy0
      have := hy y⁻¹
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', reducedTraceLinear_apply,
        inv_mul_cancel₀ hy0, reducedTraceOf_one hn] at this
      have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hnpos
      field_simp at this
      exact hn' (pow_eq_zero_iff (n := 1) one_ne_zero |>.mp (by simpa using this)))
  have heq : traceBicharacter (D := D) ψ n = fun x y =>
      ψ.complex ((((LinearMap.mul K D).compr₂ (reducedTraceLinear K n)) x) y) := by
    funext x y
    simp only [traceBicharacter, LinearMap.compr₂_apply, LinearMap.mul_apply',
      reducedTraceLinear_apply]
  rw [heq]
  exact h

/-- Some lattice is paired trivially with the integers `lattice K D 0`. -/
theorem exists_traceBicharacter_trivial [CharZero K] {n : ℕ} (hn : Module.finrank K D = n ^ 2) :
    ∃ m₁ : ℕ, ∀ y ∈ lattice K D m₁, ∀ x ∈ lattice K D 0, traceBicharacter ψ n y x = 1 := by
  have he := isSelfDualBicharacter_traceBicharacter (D := D) ψ hn
  have hev : ∀ᶠ y in 𝓝 (0 : D), ∀ x ∈ (lattice K D 0 : Set D), traceBicharacter ψ n y x = 1 := by
    refine IsCompact.eventually_forall_of_forall_eventually isCompact_lattice_zero fun x _ => ?_
    filter_upwards [he.isLocallyConstant.eventually_eq ((0 : D), x)] with p hp
    rw [hp]
    exact he.map_zero_left x
  obtain ⟨m₁, hm₁⟩ := exists_lattice_subset (K := K) hev
  exact ⟨m₁, fun y hy x hx => hm₁ hy x hx⟩

end Bicharacter

section TestFunction

variable [TopologicalSpace D] [IsModuleTopology K D]

theorem cosetIndicator_mem_schwartzBruhat [IsTopologicalAddGroup D] (L : AddSubgroup D)
    (hc : IsCompact (L : Set D)) (ho : IsOpen (L : Set D)) (c : D) :
    cosetIndicator L c ∈ schwartzBruhatSubmodule D := by
  have h := indicator_one_mem_schwartzBruhatSubmodule L hc ho
  have hcomp : cosetIndicator L c =
      (L : Set D).indicator (fun _ => (1 : ℂ)) ∘ (Homeomorph.addRight (-c)) := by
    funext x
    exact congrArg ((L : Set D).indicator (fun _ => (1 : ℂ))) (sub_eq_add_neg x c)
  rw [hcomp]
  exact ⟨h.1.comp_continuous (Homeomorph.addRight (-c)).continuous,
    h.2.comp_homeomorph (Homeomorph.addRight (-c))⟩

variable (K D) in
/-- The test function `1_{1 + L} - 1_{a + L}`, `L = lattice K D (k + 1)`. -/
def testFunction (k : ℕ) (a : D) (x : D) : ℂ :=
  cosetIndicator (lattice K D ((k : ℤ) + 1)) 1 x - cosetIndicator (lattice K D ((k : ℤ) + 1)) a x

theorem testFunction_mem_schwartzBruhat (k : ℕ) (a : D) :
    testFunction K D k a ∈ schwartzBruhatSubmodule D :=
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  Submodule.sub_mem _
    (cosetIndicator_mem_schwartzBruhat _ (isCompact_lattice _) (isOpen_lattice _) 1)
    (cosetIndicator_mem_schwartzBruhat _ (isCompact_lattice _) (isOpen_lattice _) a)

variable (K D) in
/-- The test function as a Schwartz–Bruhat function. -/
def testSB (k : ℕ) (a : D) : SchwartzBruhat D :=
  ⟨testFunction K D k a, testFunction_mem_schwartzBruhat k a⟩

@[simp]
theorem coe_testSB (k : ℕ) (a : D) : (testSB K D k a : D → ℂ) = testFunction K D k a := rfl

end TestFunction

section Support

theorem cosetIndicator_of_mem {L : AddSubgroup D} {c x : D} (h : x - c ∈ L) :
    cosetIndicator L c x = 1 := by simp [cosetIndicator, h]

theorem cosetIndicator_of_not_mem {L : AddSubgroup D} {c x : D} (h : x - c ∉ L) :
    cosetIndicator L c x = 0 := by simp [cosetIndicator, h]

/-- Where the test function is nonzero, `x` lies in `1 + L` or in `a + L`. -/
theorem testFunction_ne_zero {k : ℕ} {a x : D} (h : testFunction K D k a x ≠ 0) :
    x - 1 ∈ lattice K D ((k : ℤ) + 1) ∨ x - a ∈ lattice K D ((k : ℤ) + 1) := by
  by_contra hx
  push Not at hx
  apply h
  simp [testFunction, cosetIndicator_of_not_mem hx.1, cosetIndicator_of_not_mem hx.2]

/-- The test function vanishes outside `lattice K D 0` when `a ∈ lattice K D 0`. -/
theorem mem_lattice_zero_of_testFunction_ne_zero {k : ℕ} {a x : D} (ha : a ∈ lattice K D 0)
    (h : testFunction K D k a x ≠ 0) : x ∈ lattice K D 0 := by
  have hL : lattice K D ((k : ℤ) + 1) ≤ lattice K D 0 := lattice_antitone (by omega)
  rcases testFunction_ne_zero h with h1 | h1
  · have := add_mem (hL h1) (one_mem_lattice_zero (K := K) (D := D))
    simpa using this
  · have := add_mem (hL h1) ha
    simpa using this

end Support

section Integral

variable [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D]
  (μ : Measure D) [μ.IsAddHaarMeasure]

omit [IsModuleTopology K D] in
theorem integral_cosetIndicator [IsTopologicalAddGroup D] (L : AddSubgroup D)
    (ho : IsOpen (L : Set D)) (c : D) :
    ∫ x, cosetIndicator L c x ∂μ = (μ.real (L : Set D) : ℂ) := by
  change (∫ x, (L : Set D).indicator (fun _ => (1 : ℂ)) (x - c) ∂μ) = _
  rw [integral_sub_right_eq_self (μ := μ) (fun x => (L : Set D).indicator (fun _ => (1 : ℂ)) x) c,
    integral_indicator_const _ ho.measurableSet]
  simp

omit [IsModuleTopology K D] in
theorem integrable_cosetIndicator [IsTopologicalAddGroup D] (L : AddSubgroup D)
    (hc : IsCompact (L : Set D)) (ho : IsOpen (L : Set D)) (c : D) :
    Integrable (cosetIndicator L c) μ := by
  have h := cosetIndicator_mem_schwartzBruhat L hc ho c
  exact h.1.continuous.integrable_of_hasCompactSupport h.2

theorem integral_testFunction (k : ℕ) (a : D) : ∫ x, testFunction K D k a x ∂μ = 0 := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  simp only [testFunction]
  rw [integral_sub
    (integrable_cosetIndicator μ _ (isCompact_lattice (K := K) _) (isOpen_lattice (K := K) _) 1)
    (integrable_cosetIndicator μ _ (isCompact_lattice (K := K) _) (isOpen_lattice (K := K) _) a),
    integral_cosetIndicator μ _ (isOpen_lattice (K := K) _),
    integral_cosetIndicator μ _ (isOpen_lattice (K := K) _), sub_self]

variable (ψ : UnitaryAdditiveCharacter K) (n : ℕ)

/-- For `a ∈ lattice K D 0`, the Fourier transform of the test function vanishes at every `y`
paired trivially with `lattice K D 0`. -/
theorem simpleFourier_testFunction_eq_zero {k : ℕ} {a : D} (ha : a ∈ lattice K D 0) {y : D}
    (hy : ∀ x ∈ lattice K D 0, traceBicharacter ψ n y x = 1) :
    simpleFourier ψ n μ (testFunction K D k a) y = 0 := by
  rw [← integral_testFunction (K := K) μ k a]
  simp only [simpleFourier]
  congr 1
  funext x
  by_cases hx : testFunction K D k a x = 0
  · rw [hx, zero_mul]
  · rw [show ψ.complex (reducedTraceOf n (y * x)) = 1 from
      hy x (mem_lattice_zero_of_testFunction_ne_zero ha hx), mul_one]

omit [TopologicalSpace D] [IsModuleTopology K D] [BorelSpace D] [μ.IsAddHaarMeasure] in
/-- For `a ∈ lattice K D 0`, right multiplication by `u` does not change the Fourier transform of
the test function at `y` when `y (u - 1)` is paired trivially with `lattice K D 0`. -/
theorem simpleFourier_testFunction_mul_right {k : ℕ} {a : D} (ha : a ∈ lattice K D 0) {y u : D}
    (hy : ∀ x ∈ lattice K D 0, traceBicharacter ψ n (y * (u - 1)) x = 1) :
    simpleFourier ψ n μ (testFunction K D k a) (y * u) =
      simpleFourier ψ n μ (testFunction K D k a) y := by
  simp only [simpleFourier]
  congr 1
  funext x
  by_cases hx : testFunction K D k a x = 0
  · rw [hx, zero_mul, zero_mul]
  · have h1 := hy x (mem_lattice_zero_of_testFunction_ne_zero ha hx)
    simp only [traceBicharacter] at h1
    have h2 : y * u * x = y * x + y * (u - 1) * x := by noncomm_ring
    rw [h2, reducedTraceOf_add, AddChar.map_add_eq_mul, h1, mul_one]

theorem simpleFourier_testFunction_mem [CharZero K] (hn : Module.finrank K D = n ^ 2) (k : ℕ)
    (a : D) : simpleFourier ψ n μ (testFunction K D k a) ∈ schwartzBruhatSubmodule D := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  have h := bicharacterFourier_mem μ (isSelfDualBicharacter_traceBicharacter (D := D) ψ hn)
    (testFunction_mem_schwartzBruhat (K := K) k a)
  have heq : simpleFourier ψ n μ (testFunction K D k a) =
      bicharacterFourier μ (traceBicharacter ψ n) (testFunction K D k a) := by
    funext y
    exact simpleFourier_eq_bicharacterFourier ψ n μ _ y
  rw [heq]
  exact h

end Integral

end Langlands.Automorphic.DivisionHeckeClass
