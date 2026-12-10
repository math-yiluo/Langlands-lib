import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.InductionContinuousComparison
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement

/-! # Smooth representatives in normalized Hilbert induction -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory

namespace Langlands.RealReductive

universe u v w

private theorem isSmoothAlong_of_derivative_closed
    {G I E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : I → Multiplicative ℝ →* G} {S : Set (G → E)}
    (hc : ∀ F ∈ S, Continuous F)
    (hd : ∀ X F, F ∈ S → ∃ D ∈ S, ∀ g,
      HasDerivAt (fun t : ℝ => F (g * γ X (Multiplicative.ofAdd t))) (D g) 0)
    {F : G → E} (hF : F ∈ S) : IsSmoothAlong γ F := by
  let step (X : I) (f : S) : S := ⟨(hd X f.1 f.2).choose, (hd X f.1 f.2).choose_spec.1⟩
  let D (w : List I) := w.foldr step (⟨F, hF⟩ : S)
  exact ⟨fun w => (D w).1, rfl, fun w => hc _ (D w).2,
    fun X w => (hd X (D w).1 (D w).2).choose_spec.2⟩

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "π" => HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)
local notation "H" => harishChandraSpace R π
local notation "𝔤" => R.lieAlgebra

private theorem continuous_adjointCoefficient (ℓ : 𝔤 →ₗ[ℝ] ℝ) (Y : 𝔤) :
    Continuous fun g : G => ℓ (R.adjoint g Y) :=
  (Complex.reCLM.continuous.comp
    (R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp ℓ) Y)).congr
      fun _ => Complex.ofReal_re _

private theorem hasDerivAt_adjointCoefficient (ℓ : 𝔤 →ₗ[ℝ] ℝ) (X Y : 𝔤) (g : G) :
    HasDerivAt (fun t : ℝ => ℓ (R.adjoint (g * R.exp (t • X)) Y))
      (ℓ (R.adjoint g ⁅X, Y⁆)) 0 := by
  let L : 𝔤 →L[ℝ] ℝ := (ℓ.comp (R.adjoint g).toLinearMap).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (R.hasDerivAt_adjoint_exp_smul_apply X Y 0)
  change HasDerivAt (fun t : ℝ => ℓ (R.adjoint g (R.adjoint (R.exp (t • X)) Y)))
    (ℓ (R.adjoint g ⁅X, R.adjoint (R.exp ((0 : ℝ) • X)) Y⁆)) 0 at h
  have h₁ : (R.adjoint (R.exp ((0 : ℝ) • X))) Y = Y := by
    rw [zero_smul, R.exp_zero, map_one]
    rfl
  simpa only [h₁, map_mul, LinearEquiv.mul_apply] using h

private theorem rightDeriv_continuousInductionRepresentative (X : 𝔤) (a : H) (g : G) :
    HasDerivAt (fun t : ℝ => P.continuousInductionRepresentative σ ν a (g * R.exp (t • X)))
      (P.continuousInductionRepresentative σ ν
        (harishChandraLieOperator R π (R.adjoint g (-X)) a) g) 0 := by
  apply (P.hasDerivAt_continuousInductionRepresentative σ ν (R.adjoint g (-X)) a
    g).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change P.continuousInductionRepresentative σ ν a (g * R.exp (t • X)) =
      P.continuousInductionRepresentative σ ν a ((R.exp (t • R.adjoint g (-X)))⁻¹ * g)
    rw [← R.exp_neg, ← smul_neg, ← map_neg, neg_neg, ← map_smul, R.exp_adjoint_apply,
      inv_mul_cancel_right]

/-- Iterating right differentiation preserves the span of representatives
multiplied by polynomials in the adjoint matrix coefficients. -/
theorem isSmoothAlong_continuousInductionRepresentative (a : H) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G))
      (P.continuousInductionRepresentative σ ν a) := by
  classical
  let coeffs : Set (G → ℝ) := {f | ∃ (ℓ : 𝔤 →ₗ[ℝ] ℝ) (Y : 𝔤), f = fun g => ℓ (R.adjoint g Y)}
  let A := Algebra.adjoin ℝ coeffs
  have hA (X : 𝔤) {f : G → ℝ} (hf : f ∈ A) :
      Continuous f ∧ ∃ f' ∈ A, ∀ g,
        HasDerivAt (fun t : ℝ => f (g * R.exp (t • X))) (f' g) 0 := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨ℓ, Y, rfl⟩
      exact ⟨continuous_adjointCoefficient ℓ Y,
        fun g => ℓ (R.adjoint g ⁅X, Y⁆), Algebra.subset_adjoin ⟨ℓ, ⁅X, Y⁆, rfl⟩,
        hasDerivAt_adjointCoefficient ℓ X Y⟩
    · intro r
      exact ⟨continuous_const, 0, A.zero_mem, fun _ => hasDerivAt_const _ _⟩
    · rintro f h _ _ ⟨hfc, f', hf', hfd⟩ ⟨hhc, h', hh', hhd⟩
      exact ⟨hfc.add hhc, f' + h', A.add_mem hf' hh', fun g => (hfd g).add (hhd g)⟩
    · rintro f h hf hh ⟨hfc, f', hf', hfd⟩ ⟨hhc, h', hh', hhd⟩
      refine ⟨hfc.mul hhc, f' * h + f * h', A.add_mem (A.mul_mem hf' hh) (A.mul_mem hf hh'),
        fun g => ?_⟩
      simpa only [zero_smul, R.exp_zero, mul_one, Pi.add_apply, Pi.mul_apply, add_comm] using
        (hfd g).fun_mul (hhd g)
  let rep := P.continuousInductionRepresentative σ ν
  let gen : Set (G → σ.Space) := {F | ∃ f ∈ A, ∃ b : H, F = f • ⇑(rep b)}
  let S := Submodule.span ℝ gen
  let B := Module.finBasis ℝ 𝔤
  let c (X : 𝔤) (i : Fin (Module.finrank ℝ 𝔤)) : G → ℝ :=
    fun g => B.coord i (R.adjoint g (-X))
  have hCoe (X : 𝔤) (i : Fin (Module.finrank ℝ 𝔤)) : c X i ∈ A :=
    Algebra.subset_adjoin ⟨B.coord i, -X, rfl⟩
  have hS (X : 𝔤) {F : G → σ.Space} (hF : F ∈ S) :
      Continuous F ∧ ∃ F' ∈ S, ∀ g,
        HasDerivAt (fun t : ℝ => F (g * R.exp (t • X))) (F' g) 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, hf, b, rfl⟩
      obtain ⟨hfc, f', hf', hfd⟩ := hA X hf
      let D (i : Fin (Module.finrank ℝ 𝔤)) := harishChandraLieOperator R π (B i) b
      let FD : G → σ.Space := ∑ i, (f * c X i) • ⇑(rep (D i))
      have hFD : FD ∈ S :=
        Submodule.sum_mem S fun i _ =>
          Submodule.subset_span ⟨f * c X i, A.mul_mem hf (hCoe X i), D i, rfl⟩
      refine ⟨hfc.smul (rep b).continuous, FD + f' • ⇑(rep b),
        S.add_mem hFD (Submodule.subset_span ⟨f', hf', b, rfl⟩), fun g => ?_⟩
      let L : 𝔤 →ₗ[ℝ] σ.Space :=
        (((ContinuousMap.evalCLM ℂ g).toLinearMap.comp rep).restrictScalars ℝ).comp
          ((LinearMap.applyₗ' ℝ b).comp (harishChandraRealDerivative R π))
      have hsum : ∑ i, c X i g • rep (D i) g =
          rep (harishChandraLieOperator R π (R.adjoint g (-X)) b) g := by
        have h := congrArg L (B.sum_repr (R.adjoint g (-X)))
        rw [map_sum] at h
        simp only [map_smul] at h
        exact h
      have hval : FD g = f g • rep (harishChandraLieOperator R π (R.adjoint g (-X)) b) g := by
        rw [← hsum, Finset.smul_sum]
        simp only [FD, Finset.sum_apply, Pi.smul_apply', mul_smul]
      simpa only [Pi.smul_apply', Pi.add_apply, hval, zero_smul, R.exp_zero, mul_one] using
        (hfd g).fun_smul (P.rightDeriv_continuousInductionRepresentative σ ν X b g)
    · exact ⟨continuous_const, 0, S.zero_mem, fun _ => hasDerivAt_const _ _⟩
    · rintro F F₁ _ _ ⟨hFc, F', hF', hFd⟩ ⟨hF₁c, F₁', hF₁', hF₁d⟩
      exact ⟨hFc.add hF₁c, F' + F₁', S.add_mem hF' hF₁', fun g => (hFd g).add (hF₁d g)⟩
    · rintro r F _ ⟨hFc, F', hF', hFd⟩
      exact ⟨hFc.const_smul r, r • F', S.smul_mem r hF', fun g => (hFd g).const_smul r⟩
  have ha : (rep a : G → σ.Space) ∈ S :=
    Submodule.subset_span ⟨1, A.one_mem, a, (one_smul ℝ _).symm⟩
  refine isSmoothAlong_of_derivative_closed (S := (S : Set (G → σ.Space)))
    (fun _ hf => (hS 0 hf).1) (fun X F hF => ?_) ha
  obtain ⟨F', hF', hd⟩ := (hS X hF).2
  refine ⟨F', hF', fun g => ?_⟩
  simpa only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    using hd g

end ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The Hilbert and smooth realizations agree on the smooth compact-finite vectors,
with left translation and its Lie derivatives. -/
theorem normalizedInductionSmoothComparison :
    NormalizedInductionSmoothComparisonStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν
  let π := (P.normalizedInduction σ ν).toFrechet
  let F := P.continuousInductionRepresentative σ ν
  let incl : C(G, σ.Space) →ₗ[ℂ] G → σ.Space := ContinuousMap.coeFnLinearMap ℂ
  let represent : harishChandraSpace R π →ₗ[ℂ] P.normalizedInductionSmooth σ ν :=
    (incl.comp F).codRestrict _ fun a =>
      P.mem_normalizedInductionSmooth_of_covariant σ ν
        (P.isSmoothAlong_continuousInductionRepresentative σ ν a)
        (P.continuousInductionRepresentative_mul σ ν a)
  refine ⟨represent, fun a => ?_, fun k a => ?_, fun X a g => ?_⟩
  · apply Subtype.ext
    change P.normalizedInductionRestrict σ ν (represent a) = a.1.1
    have he : P.normalizedInductionCompactRestriction σ ν (represent a) =
        P.continuousCompactTranslate σ (F a) 1 := by
      ext k
      change F a k = F a ((1 : G)⁻¹ * k)
      rw [inv_one, one_mul]
    change ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
      (P.normalizedInductionCompactRestriction σ ν (represent a)) = a.1.1
    rw [he]
    exact P.toLp_continuousInductionRepresentative σ ν a
  · apply Subtype.ext
    funext g
    exact P.continuousInductionRepresentative_kAction σ ν k a g
  · exact P.hasDerivAt_continuousInductionRepresentative σ ν X a g

end Langlands.RealReductive
