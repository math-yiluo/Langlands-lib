import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfParametricStatement

/-!
# The constant-family case of the parametric invariant integral

Proof of `CompactCartanInvariantIntegralOfParametricStatement`: a Schwartz function `f` is the
constant family `a ↦ f` on the one-point space, whose derivatives in the parameter are `f` in
order `0` and `0` in every positive order.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal NNReal Topology

universe u v

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The derivatives in the parameter of a constant family: the function itself in order `0`,
and `0` in every positive order. -/
theorem iteratedFDeriv_const_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : R.zeroGroup → ℂ) (k : ℕ) (w : Fin k → V) (a : V) :
    (fun g => iteratedFDeriv ℝ k (fun _ : V => f g) a w) = if k = 0 then f else 0 := by
  funext g
  split_ifs with hk
  · subst hk
    simp only [iteratedFDeriv_zero_apply]
  · simp [iteratedFDeriv_const_of_ne hk]

theorem schwartzSpace_zero (d : R.IwasawaCoordinates) : R.schwartzSpace d 0 :=
  (R.schwartzSubmodule d).zero_mem

/-- The invariant integral of the zero function vanishes. -/
theorem invariantIntegral_zero (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (x : R.rhoCover 𝔥 P) :
    R.invariantIntegral 𝔥 P ν 0 x = 0 := by
  have h0 : ∀ h : R.zeroGroup,
      centralizingOrbitFunction (R.cartanSubgroup 𝔥) h (0 : R.zeroGroup → ℂ) = 0 := by
    intro h
    funext q
    by_cases hH : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {h}
    · induction q using Quotient.inductionOn with
      | h y =>
        rw [show (⟦y⟧ : LeftQuotient (R.cartanSubgroup 𝔥)) = Quotient.mk _ y from rfl,
          centralizingOrbitFunction_mk hH]
        rfl
    · simp [centralizingOrbitFunction, hH]
  simp only [invariantIntegral, cartanOrbitalIntegral, h0, Pi.zero_apply, integral_zero,
    mul_zero]

end RealReductiveGroup

open RealReductiveGroup in
/-- **The constant-family case**: `ParametricCompactCartanInvariantIntegralStatement` implies
`CompactCartanInvariantIntegralStatement`, with the same seminorm bounds. -/
theorem compactCartanInvariantIntegral_of_parametric :
    CompactCartanInvariantIntegralOfParametricStatement.{u, v} := by
  intro hpar 𝔸 _ _ _ _ _ G _ _ _ R hR 𝔥 h𝔥 P hP d μ _ μH _ _ ν hc
  obtain ⟨h1, h2, h3⟩ := hpar 𝔸 G R hR 𝔥 h𝔥 P hP d μ μH ν hc
  -- the hypotheses on the constant family `a ↦ f` on the one-point space
  have hyp1 : ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      ∀ (g : R.zeroGroup) (a : PUnit.{u + 1}),
        ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × PUnit.{u + 1} =>
          (fun _ : PUnit.{u + 1} => f) p.2 (g * R.zeroGroupExp p.1)) (0, a) :=
    fun f hf g a => by
      have h := ContDiffAt.comp ((0 : R.zeroGroupLieAlgebra), a) (hf.1 g) contDiffAt_fst
      exact h
  have hyp2 : ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      ∀ (k : ℕ) (w : Fin k → PUnit.{u + 1}) (a : PUnit.{u + 1}),
        R.schwartzSpace d (fun g => iteratedFDeriv ℝ k
          (fun a' => (fun _ : PUnit.{u + 1} => f) a' g) a w) := by
    intro f hf k w a
    rw [iteratedFDeriv_const_family f k w a]
    split_ifs
    · exact hf
    · exact schwartzSpace_zero d
  have hyp3 : ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      ∀ (k : ℕ) (w : Fin k → PUnit.{u + 1}) (left right : List R.zeroGroupLieAlgebra) (s : ℝ)
        (a₀ : PUnit.{u + 1}), ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 a₀,
          schwartzDerivativeSeminorm d left right s
            (fun g => iteratedFDeriv ℝ k
              (fun a' => (fun _ : PUnit.{u + 1} => f) a' g) a w) ≤ C := by
    intro f hf k w left right s a₀
    refine ⟨(schwartzDerivativeSeminorm d left right s
      (fun g => iteratedFDeriv ℝ k (fun _ : PUnit.{u + 1} => f g) a₀ w)).toNNReal,
      Filter.Eventually.of_forall fun a => ?_⟩
    have ha : a = a₀ := Subsingleton.elim _ _
    subst ha
    rw [ENNReal.coe_toNNReal]
    exact (lt_of_le_of_lt (HarishChandraSchwartz.nu_mono (fun _ => R.cartanLength_nonneg _)
      (le_max_left s 0) _) ((hyp2 f hf k w a).2 left right (max s 0) (le_max_right s 0))).ne
  -- the extensions of the constant family, read at the point of the one-point space
  have hE : ∀ (f : R.zeroGroup → ℂ) (U : Set (R.rhoCover 𝔥 P)) (E : R.rhoCover 𝔥 P → PUnit.{u + 1} → ℂ),
      (∀ x ∈ U, ∀ a₀ : PUnit.{u + 1},
        ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × PUnit.{u + 1} =>
          R.rhoCoverExtend 𝔥 P (fun y => E y p.2)
            (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) p.1)) (0, a₀)) →
      (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ (k : ℕ) (w : Fin k → PUnit.{u + 1}) (a : PUnit.{u + 1}),
        iteratedFDeriv ℝ k (E x) a w =
          R.invariantIntegral 𝔥 P ν (fun g => iteratedFDeriv ℝ k
            (fun a' => (fun _ : PUnit.{u + 1} => f) a' g) a w) x) →
      R.IsRhoCoverSmoothOn 𝔥 P U (fun x => E x PUnit.unit) ∧
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x PUnit.unit = R.invariantIntegral 𝔥 P ν f x := by
    intro f U E hsm hid
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact (hsm x hx PUnit.unit).comp (x := (0 : R.cartanZeroLieAlgebra 𝔥))
        (contDiffAt_id.prodMk contDiffAt_const)
    · have := hid x hx 0 Fin.elim0 PUnit.unit
      rw [iteratedFDeriv_const_family f 0 Fin.elim0 PUnit.unit,
        iteratedFDeriv_zero_apply] at this
      simpa only [↓reduceIte] using this
  refine ⟨fun f hf => ?_, fun word r hr => ?_, fun f hf => ?_⟩
  · obtain ⟨E, hsm, hid⟩ := h1 PUnit.{u + 1} (fun _ => f) (hyp1 f hf) (hyp2 f hf) (hyp3 f hf)
    exact ⟨fun x => E x PUnit.unit, hE f _ E hsm hid⟩
  · obtain ⟨C, n, left, right, s, hb⟩ := h2 word r hr
    refine ⟨C, n, left, right, s, fun f hf E hsm hEF => ?_⟩
    have hid : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, ∀ (k : ℕ) (w : Fin k → PUnit.{u + 1})
        (a : PUnit.{u + 1}),
        iteratedFDeriv ℝ k (fun _ : PUnit.{u + 1} => E x) a w =
          R.invariantIntegral 𝔥 P ν (fun g => iteratedFDeriv ℝ k
            (fun a' => (fun _ : PUnit.{u + 1} => f) a' g) a w) x := by
      intro x hx k w a
      rw [iteratedFDeriv_const_family f k w a]
      split_ifs with hk
      · subst hk
        rw [iteratedFDeriv_zero_apply, hEF x hx]
      · rw [iteratedFDeriv_const_of_ne hk, invariantIntegral_zero]
        rfl
    have := hb PUnit.{u + 1} (fun _ => f) (hyp1 f hf) (hyp2 f hf) (hyp3 f hf)
      (fun x _ => E x)
      (fun x hx a₀ => (hsm x hx).comp (x := ((0 : R.cartanZeroLieAlgebra 𝔥), a₀)) contDiffAt_fst)
      hid 0 Fin.elim0 PUnit.unit
    rw [iteratedFDeriv_const_family f 0 Fin.elim0 PUnit.unit] at this
    simpa only [iteratedFDeriv_zero_apply, ↓reduceIte] using this
  · obtain ⟨E, hsm, hid⟩ := h3 PUnit.{u + 1} (fun _ => f) (hyp1 f hf) (hyp2 f hf) (hyp3 f hf)
    exact ⟨fun x => E x PUnit.unit, hE f _ E hsm hid⟩

end Langlands.RealReductive

end
