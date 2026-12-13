import Langlands.Representation.Archimedean.CartanRadialSection

/-! # The translation round trip for local characters on a regular Cartan chart -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra SmoothCartesianGerm
open scoped Langlands.Analysis.SmoothCartesianGerm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "Test" => ManifoldTestFunction I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

open Langlands.RealReductive

open scoped Classical

variable {K : Type*} [Fintype K]

/-- On a translated slice, `Θ'` is obtained by applying `z` to local invariant
representatives of `Θ` times a finite sum of exponentials. -/
def IsCartanCharacterTranslation (χ : F → G) (e : Fℂ ≃ₗ[ℂ] H) (b : G) (V : Set F)
    (μ : K → H →ₗ[ℂ] ℂ) (c : K → ℂ) (z : Z) (Θ Θ' : G → ℂ) : Prop :=
  ∀ x ∈ V, ∃ f : Test,
    (∀ᶠ y in 𝓝 x, (f : G → ℂ) (b * χ y) =
      Θ (b * χ y) * ∑ i, c i * Complex.exp (μ i (e (1 ⊗ₜ[ℝ] y)))) ∧
    IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
    rightEnvelopingEvaluation (b * χ x) f z.val = Θ' (b * χ x)

variable {B}
variable {χ : F → G} {e : (ℂ ⊗[ℝ] F) ≃ₗ[ℂ] H} {b : G} {a : Fin B.n → ℂ} {V : Set F}

namespace IsRegularCartanChart

omit [FiniteDimensional ℝ F] [T2Space G] in
theorem denominator_ne_zero (hc : IsRegularCartanChart B χ e b a V)
    (ρ : H →ₗ[ℂ] ℂ) {x : F} (hx : x ∈ V) : cartanChamberDenominator B ρ e a x ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  exact sub_ne_zero.mpr fun hi => (ne_of_lt i.2) (hc.regular x hx i hi.symm)

/-- Translating a numerator section gives the numerator of the translated character. -/
theorem numerator_translation (hc : IsRegularCartanChart B χ e b a V)
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H) (hV : IsOpen V)
    (μ : K → H →ₗ[ℂ] ℂ) (c : K → ℂ) (n : ℕ) (z : Z) {Θ Θ' : G → ℂ}
    (htr : IsCartanCharacterTranslation χ e b V μ c (cartanPrimaryProjector n z) Θ Θ')
    (m : smoothSections hV) (hm : ∀ x ∈ V, sectionEvaluation hV m x =
      cartanChamberDenominator B (C.rho X) e a x * Θ (b * χ x)) :
    ∀ x ∈ V, sectionEvaluation hV
      (cartanRadialTranslation hV e μ n c (cartanRadialSymbol B (C.rho X) e z) m) x =
      cartanChamberDenominator B (C.rho X) e a x * Θ' (b * χ x) := by
  intro x hx
  obtain ⟨f, hf, hinv, hval⟩ := htr x hx
  rw [← hval]
  refine hc.sectionEvaluation_radialTranslation hC hX C hV m μ c hx f ?_ hinv n z
  filter_upwards [hf, hV.mem_nhds hx] with y hy hyV
  rw [hy, hm y hyV, mul_assoc]

local notation "W" => rootReflectionGroup H
local notation "N" => Fintype.card W

omit [T2Space G] [FiniteDimensional ℝ F] in
private theorem eval_symbol_parameter (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (C : WeightBasis H) (e : Fℂ ≃ₗ[ℂ] H) (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    SymmetricAlgebra.lift (e.dualMap Λ) (cartanRadialSymbol B (C.rho X) e z) =
      highestWeightParameterCharacter hC Λ z := by
  rw [highestWeightParameterCharacter_eq_verma hC hX C]
  exact eval_cartanRadialSymbol B hC hX _ Λ e z

set_option maxHeartbeats 600000 in
/-- A translation from the wall to a regular orbit and back multiplies the
initial local character by the stabilizer order on the whole chart. -/
theorem character_roundTrip [Fintype W] (hc : IsRegularCartanChart B χ e b a V)
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H) (hV : IsOpen V)
    (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (μ : K → H →ₗ[ℂ] ℂ)
    (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    (c d : K → ℂ) (hcd : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → c i * d i = 1)
    (p q : Z)
    (hp : ∀ (α : H →ₗ[ℂ] ℂ), (∃ t : W, t.val α = Λ₀) →
      ∀ i, highestWeightParameterCharacter hC (α - μ i) p =
        if ∃ s : W, s.val (α - μ i) = Λ₁ then 1 else 0)
    (hq : ∀ (α : H →ₗ[ℂ] ℂ), (∃ t : W, t.val α = Λ₀) →
      ∀ i j, highestWeightParameterCharacter hC (α - μ i + μ j) q =
        if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then 1 else 0)
    (Θ Θ' Θ'' : G → ℂ)
    (hLocal : ∀ x ∈ V, ∃ f : Test,
      (f : G → ℂ) =ᶠ[𝓝 (b * χ x)] Θ ∧
      IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
      ∀ z : Z, rightEnvelopingEvaluation (b * χ x) f z.val =
        highestWeightParameterCharacter hC Λ₀ z * (f : G → ℂ) (b * χ x))
    (hup : IsCartanCharacterTranslation χ e b V (-μ) c (cartanPrimaryProjector N p) Θ Θ')
    (hdown : IsCartanCharacterTranslation χ e b V μ d (cartanPrimaryProjector N q) Θ' Θ'') :
    ∀ x ∈ V, Θ'' (b * χ x) =
      ((Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) * Θ (b * χ x) := by
  obtain ⟨m, hm, heigen⟩ := hc.exists_invariant_numerator hC hX C hV Λ₀ Θ hLocal
  have h₁ := hc.numerator_translation hC hX C hV _ _ _ _ hup m hm
  have h₂ := hc.numerator_translation hC hX C hV _ _ _ _ hdown _ h₁
  have hround := cartanRadialTranslation_roundTrip hV e Λ₀ Λ₁ μ hreg h c d hcd
    (cartanRadialSymbol B (C.rho X) e p) (cartanRadialSymbol B (C.rho X) e q)
  have heq := hround
    (fun α ha i => (eval_symbol_parameter (B := B) hC hX C e _ p).trans (hp α ha i))
    (fun α ha i j => (eval_symbol_parameter (B := B) hC hX C e _ q).trans (hq α ha i j))
    m heigen
  intro x hx
  apply mul_left_cancel₀ (hc.denominator_ne_zero (C.rho X) hx)
  rw [← h₂ x hx, heq, map_smul, Pi.smul_apply, smul_eq_mul, hm x hx]
  exact mul_left_comm _ _ _

end IsRegularCartanChart

end Langlands.Archimedean
