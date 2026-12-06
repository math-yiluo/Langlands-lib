import Langlands.Analysis.ConvexCoverCechExact

/-! # Exactness of the convex-cover Čech complex over the rationals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

universe u v w w'

variable {X : Type u} {S : Type v} {U : S → Set X}

/-- In the augmented Čech complex, the degree-zero cycles are constant and
every positive-degree cycle is a boundary. -/
def CechCoefficientsExact (U : S → Set X) (W : Type w) [AddCommGroup W] : Prop :=
  (∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 →
    ∃ x : W, ∀ σ, c σ = x) ∧
  ∀ (p : ℕ) (c : CechSimplex U (p + 1) → W), cechDifferential U W (p + 1) c = 0 →
    ∃ b : CechSimplex U p → W, cechDifferential U W p b = c

/-- Postcomposition with an additive homomorphism commutes with the ordered
Čech differential. -/
theorem cechDifferential_comp_addHom {W : Type w} {V : Type w'}
    [AddCommGroup W] [AddCommGroup V] (f : W →+ V) (p : ℕ) (c : CechSimplex U p → W) :
    cechDifferential U V p (f ∘ c) = f ∘ cechDifferential U W p c := by
  funext σ
  simp only [cechDifferential, Function.comp_apply, map_sum, map_zsmul]

private theorem CechCoefficientsExact.of_retract {W : Type w} {V : Type w'}
    [AddCommGroup W] [AddCommGroup V] (h : CechCoefficientsExact U V)
    (e : W →+ V) (r : V →+ W) (hr : Function.LeftInverse r e) :
    CechCoefficientsExact U W := by
  have map_cycle (p : ℕ) (c : CechSimplex U p → W) (hc : cechDifferential U W p c = 0) :
      cechDifferential U V p (e ∘ c) = 0 := by
    rw [cechDifferential_comp_addHom, hc]
    funext σ
    exact e.map_zero
  constructor
  · intro c hc
    obtain ⟨v, hv⟩ := h.1 (e ∘ c) (map_cycle 0 c hc)
    exact ⟨r v, fun σ => (hr (c σ)).symm.trans (congrArg r (hv σ))⟩
  · intro p c hc
    obtain ⟨b, hb⟩ := h.2 p (e ∘ c) (map_cycle (p + 1) c hc)
    refine ⟨r ∘ b, ?_⟩
    rw [cechDifferential_comp_addHom, hb]
    exact funext fun σ => hr (c σ)

private theorem CechCoefficientsExact.pi {W : Type w} [AddCommGroup W]
    (h : CechCoefficientsExact U W) (I : Type w') : CechCoefficientsExact U (I → W) := by
  have cycle_eval (p : ℕ) (c : CechSimplex U p → I → W)
      (hc : cechDifferential U (I → W) p c = 0) (i : I) :
      cechDifferential U W p (fun σ => c σ i) = 0 := by
    funext σ
    simpa only [cechDifferential, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congrFun (congrFun hc σ) i
  constructor
  · intro c hc
    choose x hx using fun i => h.1 (fun σ => c σ i) (cycle_eval 0 c hc i)
    exact ⟨x, fun σ => funext fun i => hx i σ⟩
  · intro p c hc
    choose b hb using fun i => h.2 p (fun σ => c σ i) (cycle_eval (p + 1) c hc i)
    refine ⟨fun σ i => b i σ, ?_⟩
    funext σ i
    simpa only [cechDifferential, Finset.sum_apply, Pi.smul_apply] using congrFun (hb i) σ

/-- For a convex open cover of a convex union and coefficients in an
arbitrary rational vector space, the ordered Čech complex is exact in
positive degrees and its degree-zero cocycles are constant cochains. -/
def ConvexCoverCechRationalExactStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Type v} {U : S → Set E}, (∀ s, IsOpen (U s)) → (∀ s, Convex ℝ (U s)) →
    Convex ℝ (⋃ s, U s) → ∀ (W : Type w) [AddCommGroup W] [Module ℚ W], CechCoefficientsExact U W

theorem convexCoverCechExact_rat : ConvexCoverCechRationalExactStatement.{u, v, w} := by
  intro E _ _ _ S U hopen hconv hunion W _ _
  let I := Module.Basis.ofVectorSpaceIndex ℚ W
  let b : Module.Basis I ℚ W := Module.Basis.ofVectorSpace ℚ W
  let e : W →ₗ[ℚ] (I → ℝ) := LinearMap.pi fun i =>
    (Algebra.linearMap ℚ ℝ).comp (b.coord i)
  have he : Function.Injective e := by
    intro x y h
    apply b.repr.injective
    ext i
    exact (algebraMap ℚ ℝ).injective (congrFun h i)
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  have h : CechCoefficientsExact U ℝ :=
    convexCoverCechExact E S U hopen hconv hunion ℝ
  exact (h.pi I).of_retract e.toAddMonoidHom r.toAddMonoidHom fun x =>
    LinearMap.congr_fun hr x

end Langlands.Analysis
