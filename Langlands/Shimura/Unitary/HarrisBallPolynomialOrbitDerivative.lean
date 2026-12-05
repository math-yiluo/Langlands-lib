import Langlands.Shimura.Unitary.HarrisBallWeightedDerivative

/-! # The polynomial domain of the infinitesimal ball action -/

noncomputable section

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "R" => MvPolynomial (BallLeviVariable r) ℂ
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "J" => signatureMatrix (r + 1) r

/-- The algebraic sum of the homogeneous degrees in invariant `L²`. -/
abbrev ballPolynomialDomain (W : BallSectionWeight r F) : Submodule ℂ L² :=
  ⨆ j, ballHomogeneousDegree W j

theorem ballPolynomialDomain_eq_span (W : BallSectionWeight r F) :
    ballPolynomialDomain W =
      Submodule.span ℂ (Set.range fun pv : P × F => ballPolynomialToLp W pv.1 pv.2) := by
  rw [ballPolynomialDomain, iSup_ballHomogeneousDegree, ballPolynomials, Submodule.map_span,
    ← Set.range_comp]
  rfl

theorem ballPolynomialToLp_mem_ballPolynomialDomain (W : BallSectionWeight r F) (p : P) (v : F) :
    ballPolynomialToLp W p v ∈ ballPolynomialDomain W := by
  rw [ballPolynomialDomain_eq_span]
  exact Submodule.subset_span ⟨(p, v), rfl⟩

variable (τ : BallLeviAction r F) (W : BallSectionWeight r F)

local notation "E" => ballPolynomialDomain W

theorem exists_hasDerivAt_ballPolynomialDomain (hτ : τ.IsRegular)
    (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {a : ℝ → A} {X : A} (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0)
    {v : L²} (hv : v ∈ E) :
    ∃ d ∈ E, HasDerivAt (fun t => ballInducedOperator τ.stabilizerAction (hm t) v) d 0 := by
  obtain ⟨n, q, T, hT⟩ := hτ
  rw [ballPolynomialDomain_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨p, w⟩, rfl⟩ := hv
    exact ⟨ballWeightedPolynomialTangent W q T X p w,
      ballWeightedPolynomialTangent_mem_iSup W q T X p w,
      hasDerivAt_ballInducedOperator_ballPolynomialToLp τ W hW q T hT hm h0 ha hi p w⟩
  | zero =>
    simpa only [map_zero] using ⟨0, Submodule.zero_mem E, hasDerivAt_const 0 (0 : L²)⟩
  | add v w _ _ hv hw =>
    obtain ⟨dv, hdv, hv⟩ := hv
    obtain ⟨dw, hdw, hw⟩ := hw
    exact ⟨dv + dw, Submodule.add_mem _ hdv hdw, by simpa only [map_add] using hv.fun_add hw⟩
  | smul c v _ hv =>
    obtain ⟨dv, hdv, hv⟩ := hv
    exact ⟨c • dv, Submodule.smul_mem _ _ hdv, by
      simpa only [map_smul] using hv.fun_const_smul c⟩

/-- The infinitesimal operator on the polynomial domain, along a real
form-preserving matrix curve through the identity. -/
def ballPolynomialOrbitDerivative (hτ : τ.IsRegular)
    (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {a : ℝ → A} {X : A} (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0) : Module.End ℂ E := by
  let U (t : ℝ) := ballInducedOperator τ.stabilizerAction (hm t)
  let d (v : E) : L² := deriv (fun t => U t v.val) 0
  have hd (v : E) : d v ∈ E ∧ HasDerivAt (fun t => U t v.val) (d v) 0 := by
    obtain ⟨dv, hdv, hv⟩ := exists_hasDerivAt_ballPolynomialDomain τ W hτ hW hm h0 ha hi v.property
    have heq : d v = dv := hv.deriv
    rw [heq]
    exact ⟨hdv, hv⟩
  refine ⟨⟨fun v => ⟨d v, (hd v).1⟩, ?_⟩, ?_⟩
  · intro v w
    apply Subtype.ext
    have hadd := (hd v).2.fun_add (hd w).2
    exact ((hd (v + w)).2).unique (by simpa only [Submodule.coe_add, map_add] using hadd)
  · intro c v
    apply Subtype.ext
    change d (c • v) = c • d v
    have hsmul := (hd v).2.fun_const_smul c
    exact ((hd (c • v)).2).unique (by
      simpa only [Submodule.coe_smul, map_smul] using hsmul)

theorem hasDerivAt_ballPolynomialOrbitDerivative (hτ : τ.IsRegular)
    (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {a : ℝ → A} {X : A} (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0) (v : E) :
    HasDerivAt (fun t => ballInducedOperator τ.stabilizerAction (hm t) v.val)
      ((ballPolynomialOrbitDerivative τ W hτ hW hm h0 ha hi v : E) : L²) 0 := by
  obtain ⟨d, _, hd⟩ := exists_hasDerivAt_ballPolynomialDomain τ W hτ hW hm h0 ha hi v.property
  change HasDerivAt _ (deriv (fun t => ballInducedOperator τ.stabilizerAction (hm t) v.val) 0) 0
  rw [hd.deriv]
  exact hd

theorem ballPolynomialOrbitDerivative_apply_polynomial (hτ : τ.IsRegular)
    (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {n : ℕ} (q : Fin n → R) (T : Fin n → F →L[ℂ] F)
    (hT : ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (q i) • T i)
    {a : ℝ → A} {X : A} (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0) (p : P) (v : F) :
    (ballPolynomialOrbitDerivative τ W hτ hW hm h0 ha hi
      ⟨ballPolynomialToLp W p v, ballPolynomialToLp_mem_ballPolynomialDomain W p v⟩ : L²) =
      ballWeightedPolynomialTangent W q T X p v := by
  exact (hasDerivAt_ballPolynomialOrbitDerivative τ W hτ hW hm h0 ha hi _).unique
    (hasDerivAt_ballInducedOperator_ballPolynomialToLp τ W hW q T hT hm h0 ha hi p v)

end Langlands.Shimura
