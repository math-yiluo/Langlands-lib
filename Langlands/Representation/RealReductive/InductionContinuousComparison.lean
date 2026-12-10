import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.InductionCompactContinuous
import Langlands.Representation.RealReductive.InductionContinuousTranslation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Continuous induced representatives and their left derivatives -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "K" => R.maximalCompact
local notation "μK" => R.maximalCompactHaar
local notation "V" => P.normalizedInductionSpace σ ν
local notation "LpK" => Lp σ.Space 2 μK
local notation "π" => HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)
local notation "H" => harishChandraSpace R π

private theorem exists_compactInductionRepresentative (a : H) :
    ∃ ψ : C(K, σ.Space), ContinuousMap.toLp 2 μK ℂ ψ = (a.1 : V).1 ∧
      P.IsCompactCovariant σ ψ :=
  P.exists_continuousMap_toLp_of_compactFinite σ ν (a.1 : V) (HarishChandraSpace.kFinite a.2)

private def compactInductionRepresentative (a : H) : C(K, σ.Space) :=
  (P.exists_compactInductionRepresentative σ ν a).choose

private theorem toLp_compactInductionRepresentative (a : H) :
    ContinuousMap.toLp 2 μK ℂ (P.compactInductionRepresentative σ ν a) = (a.1 : V).1 :=
  (P.exists_compactInductionRepresentative σ ν a).choose_spec.1

private theorem isCompactCovariant_compactInductionRepresentative (a : H) :
    P.IsCompactCovariant σ (P.compactInductionRepresentative σ ν a) :=
  (P.exists_compactInductionRepresentative σ ν a).choose_spec.2

private def compactInductionRepresentativeLinear : H →ₗ[ℂ] C(K, σ.Space) where
  toFun := P.compactInductionRepresentative σ ν
  map_add' a b := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μK
    rw [map_add, P.toLp_compactInductionRepresentative, P.toLp_compactInductionRepresentative,
      P.toLp_compactInductionRepresentative]
    rfl
  map_smul' c a := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μK
    rw [map_smul, P.toLp_compactInductionRepresentative, P.toLp_compactInductionRepresentative]
    rfl

/-- The unique continuous covariant representative of a smooth compact-finite induced vector. -/
def continuousInductionRepresentative : H →ₗ[ℂ] C(G, σ.Space) where
  toFun a := ⟨P.compactExtension σ ν (P.compactInductionRepresentative σ ν a),
    continuous_compactExtension (P.isCompactCovariant_compactInductionRepresentative σ ν a)
      (P.compactInductionRepresentative σ ν a).continuous⟩
  map_add' a b := by
    ext g
    change P.compactExtension σ ν (P.compactInductionRepresentativeLinear σ ν (a + b)) g =
      P.compactExtension σ ν (P.compactInductionRepresentativeLinear σ ν a) g +
        P.compactExtension σ ν (P.compactInductionRepresentativeLinear σ ν b) g
    rw [map_add]
    simp only [compactExtension, ContinuousMap.add_apply, map_add]
  map_smul' c a := by
    ext g
    change P.compactExtension σ ν (P.compactInductionRepresentativeLinear σ ν (c • a)) g =
      c • P.compactExtension σ ν (P.compactInductionRepresentativeLinear σ ν a) g
    rw [map_smul]
    simp only [compactExtension, ContinuousMap.smul_apply, map_smul]

theorem continuousInductionRepresentative_mul (a : H) (g : G) (s : P.inducingSubgroup) :
    P.continuousInductionRepresentative σ ν a (g * s) =
      P.inducingRep σ ν s⁻¹ (P.continuousInductionRepresentative σ ν a g) :=
  compactExtension_mul (P.isCompactCovariant_compactInductionRepresentative σ ν a) g s

theorem toLp_continuousInductionRepresentative (a : H) :
    ContinuousMap.toLp 2 μK ℂ
      (P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν a) 1) =
        (a.1 : V).1 := by
  have h : P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν a) 1 =
      P.compactInductionRepresentative σ ν a := by
    ext k
    change P.compactExtension σ ν (P.compactInductionRepresentative σ ν a) ((1 : G)⁻¹ * k) =
      P.compactInductionRepresentative σ ν a k
    rw [inv_one, one_mul]
    exact compactExtension_apply_compact (P.isCompactCovariant_compactInductionRepresentative σ ν a) k
  rw [h, P.toLp_compactInductionRepresentative]

theorem continuousInductionRepresentative_kAction (k : K) (a : H) (g : G) :
    P.continuousInductionRepresentative σ ν (harishChandraKAction R π k a) g =
      P.continuousInductionRepresentative σ ν a ((k : G)⁻¹ * g) := by
  let b := harishChandraKAction R π k a
  have h :=
    P.toLp_continuousCompactTranslate σ ν (P.continuousInductionRepresentative σ ν a)
      (P.continuousInductionRepresentative_mul σ ν a) (a.1 : V)
      (P.toLp_continuousInductionRepresentative σ ν a) (k : G)
  have he : P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν b) 1 =
      P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν a) (k : G) :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μK
      ((P.toLp_continuousInductionRepresentative σ ν b).trans h.symm)
  obtain ⟨j, s, rfl⟩ := P.exists_compact_mul_inducing g
  change P.continuousInductionRepresentative σ ν b (j * s) = _
  rw [P.continuousInductionRepresentative_mul, ← mul_assoc, P.continuousInductionRepresentative_mul]
  congr 1
  have hj := congrArg (fun ψ : C(K, σ.Space) => ψ j) he
  change P.continuousInductionRepresentative σ ν b ((1 : G)⁻¹ * j) =
    P.continuousInductionRepresentative σ ν a ((k : G)⁻¹ * j) at hj
  simpa only [inv_one, one_mul] using hj

private theorem hasDerivAt_of_hasDerivAt_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hL : Function.Injective L) {p q : ℝ → E} (hq : Continuous q)
    (hd : ∀ t, HasDerivAt (L ∘ p) (L (q t)) t) (t : ℝ) :
    HasDerivAt p (q t) t := by
  have he (s : ℝ) : (∫ x in 0..s, q x) = p s - p 0 := by
    apply hL
    rw [← L.intervalIntegral_comp_comm (hq.intervalIntegrable 0 s), map_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) ((L.continuous.comp hq).intervalIntegrable _ _)
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  apply (hFTC.add_const (p 0)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    change p s = (∫ x in 0..s, q x) + p 0
    rw [he, sub_add_cancel]

/-- The pointwise left derivative of a representative is the representative
of the derived Hilbert action. -/
theorem hasDerivAt_continuousInductionRepresentative (X : R.lieAlgebra) (a : H) (g : G) :
    HasDerivAt (fun t : ℝ => P.continuousInductionRepresentative σ ν a ((R.exp (t • X))⁻¹ * g))
      (P.continuousInductionRepresentative σ ν (harishChandraLieOperator R π X a) g) 0 := by
  let b := harishChandraLieOperator R π X a
  let γ (t : ℝ) := R.exp (t • X)
  let p := P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν a) ∘ γ
  let q := P.continuousCompactTranslate σ (P.continuousInductionRepresentative σ ν b) ∘ γ
  let L : C(K, σ.Space) →L[ℂ] LpK := ContinuousMap.toLp 2 μK ℂ
  have hγ : Continuous γ := R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hq : Continuous q := (P.continuous_continuousCompactTranslate σ _).comp hγ
  have hp (t : ℝ) : L (p t) = (P.normalizedInductionRep σ ν (γ t) (a.1 : V) : LpK) :=
    P.toLp_continuousCompactTranslate σ ν _ (P.continuousInductionRepresentative_mul σ ν a)
      (a.1 : V) (P.toLp_continuousInductionRepresentative σ ν a) (γ t)
  have hqLp (t : ℝ) : L (q t) = (P.normalizedInductionRep σ ν (γ t) (b.1 : V) : LpK) :=
    P.toLp_continuousCompactTranslate σ ν _ (P.continuousInductionRepresentative_mul σ ν b)
      (b.1 : V) (P.toLp_continuousInductionRepresentative σ ν b) (γ t)
  have hlie : HasLieDerivativeFrechet R π X (a.1 : V) (b.1 : V) :=
    hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth a.2) X
  have hd (t : ℝ) : HasDerivAt (L.restrictScalars ℝ ∘ p) (L (q t)) t := by
    have h := hasDerivAt_action_exp_smul (P.normalizedInduction σ ν) hlie t
    have h' := ((V).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    rw [show (L.restrictScalars ℝ ∘ p) = (fun s =>
      (P.normalizedInductionRep σ ν (γ s) (a.1 : V) : LpK)) from funext hp, hqLp]
    exact h'
  have hL : Function.Injective (L.restrictScalars ℝ) :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μK
  have h := hasDerivAt_of_hasDerivAt_comp (L.restrictScalars ℝ) hL hq hd 0
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  let ev : C(K, σ.Space) →L[ℂ] σ.Space :=
    (P.inducingRep σ ν s⁻¹).comp (ContinuousMap.evalCLM ℂ k)
  have he := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hval : ev (q 0) = P.continuousInductionRepresentative σ ν b (k * s) := by
    change P.inducingRep σ ν s⁻¹ (P.continuousInductionRepresentative σ ν b ((γ 0)⁻¹ * k)) = _
    rw [show γ 0 = 1 by simp [γ], inv_one, one_mul, P.continuousInductionRepresentative_mul]
  change HasDerivAt _ (ev (q 0)) 0 at he
  rw [hval] at he
  apply he.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change P.continuousInductionRepresentative σ ν a ((γ t)⁻¹ * (k * s)) =
      P.inducingRep σ ν s⁻¹ (P.continuousInductionRepresentative σ ν a ((γ t)⁻¹ * k))
    rw [← mul_assoc, P.continuousInductionRepresentative_mul]

end Langlands.RealReductive.ParabolicPair
