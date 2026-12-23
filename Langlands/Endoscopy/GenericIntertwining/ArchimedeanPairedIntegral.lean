import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylReflection

/-! Two values of a projected section in a single Weyl integral. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive MeasureTheory
open private integralAt_map from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylComponents

universe u v b
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {c : Component H G} {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- Reconstruct a value from the selected constituent at two arguments. -/
def pairValues (c : Component H G) (L J : U →L[ℂ] E) (f : G → U) (g : G) : E :=
  L (f g) + J (f (g * c.ε))

namespace WeylReflection
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {P Q R : ParabolicPair S}
  {w : WeylLift P Q} (r : WeylReflection c w)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}
  [CompleteSpace E]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
private theorem shifted_kernel (f : c.induced P σ ν none) (b : Bool) (x : H) (n : radical Q) :
    σ.action r.m⁻¹ (w.kernel (c.res _ none (!b) f) (c.τ x)
      (r.changeVariables (Quotient.mk _ n))) = f.val (c.chart b (x * (n : H)⁻¹ * w.rep) * c.ε) := by
  rw [chart_ε, map_mul, map_mul, map_inv c.τ, r.rep, ← mul_assoc]
  exact (ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth
    (c.res _ none (!b) f).property (c.τ x * (r.onTarget n : H)⁻¹ * w.rep) _ r.m.property).symm

private theorem paired_aux {a : G} {M : Subgroup H}
    (ha : ∀ x, x ∈ movedRadical (radical P) w.rep ↔ c.inc x ∈ movedRadical (M.map c.inc) a)
    [MeasurableSpace (WeylQuotient (M.map c.inc) ((radical Q).map c.inc) a)]
    [BorelSpace (WeylQuotient (M.map c.inc) ((radical Q).map c.inc) a)]
    {T : w.Operator σ ν} (hT : w.Realizes μ T) (hμ : μ.map r.changeVariables = μ)
    (L J : σ.Space →L[ℂ] E) (f : c.induced P σ ν none) (F : G → E)
    (hF : ∀ z, F (z * a) = c.pairValues L J f.val (z * c.inc w.rep)) (g : G) :
    IntegralAt (M.map c.inc) ((radical Q).map c.inc) a (μ.map (c.onDomain ha)) F g
      (c.pairValues L (J.comp (σ.action r.m⁻¹))
        (lift T (c.compatible_none none _) f).val g) := by
  obtain ⟨b,x,rfl⟩ := c.exists_chart g
  let d := r.changeVariables.toMeasurableEquiv
  have hd : MeasurePreserving d μ μ := ⟨d.measurable,hμ⟩
  let K₀ := w.kernel (c.res _ none b f) x
  let K₁ := w.kernel (c.res _ none (!b) f) (c.τ x)
  let B := J.comp (σ.action r.m⁻¹)
  have h₀ := hT (c.res _ none b f) x
  have h₁ := hT (c.res _ none (!b) f) (c.τ x)
  have hi : Integrable (K₁ ∘ d) μ := hd.integrable_comp_of_integrable h₁.1
  have he : (∫ q, (K₁ ∘ d) q ∂μ) = ∫ q, K₁ q ∂μ := by
    conv_rhs => rw [← hd.map_eq, integral_map_equiv]
    rfl
  refine integralAt_map ha (fun q => L (K₀ q) + B ((K₁ ∘ d) q)) ?_
    ((L.integrable_comp h₀.1).add (B.integrable_comp hi)) ?_
  · intro n
    rw [hF, ← map_inv, ← chart_mul, ← chart_mul, pairValues]
    exact congrArg (L (K₀ (Quotient.mk _ n)) + ·) (congrArg J (r.shifted_kernel f b x n))
  · rw [integral_add (L.integrable_comp h₀.1) (B.integrable_comp hi),
      L.integral_comp_comm h₀.1, B.integral_comp_comm hi, he]
    have hj (i : Bool) (y : H) : (T (c.res _ none i f)).val y =
        (lift T (c.compatible_none none _) f).val (c.chart i y) :=
      congrArg (fun u => u.val y) (res_lift T (c.compatible_none none _) f i).symm
    unfold K₁
    rw [h₀.2, h₁.2, hj, hj, pairValues, chart_ε]

/-- Both contributions use the same connected operator, with the zero Levi
correction on the reflected contribution. -/
theorem paired_inc
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    {T : w.Operator σ ν} (hT : w.Realizes μ T) (hμ : μ.map r.changeVariables = μ)
    (L J : σ.Space →L[ℂ] E) (f : c.induced P σ ν none) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep)
      (μ.map (c.domainInc w)) (c.pairValues L J f.val) g
      (c.pairValues L (J.comp (σ.action r.m⁻¹))
        (lift T (c.compatible_none none _) f).val g) := by
  exact r.paired_aux _ hT hμ L J f _ (fun _ => rfl) g

/-- For a negative representative first move the selected section to the
reflected inducing data. -/
theorem paired_outer (e : c.Outer R P)
    [MeasurableSpace (WeylQuotient ((radical R).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    [BorelSpace (WeylQuotient ((radical R).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    {τ : HilbertRepresentation.{v,b} R.zeroLeviSubgroup} {ν₀ : R.ComplexDual}
    {T : w.Operator (e.act τ) (e.parameter ν₀)} (hT : w.Realizes μ T)
    (hμ : μ.map r.changeVariables = μ) (L J : τ.Space →L[ℂ] E)
    (f : c.induced R τ ν₀ none) (g : G) :
    IntegralAt ((radical R).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε)
      (μ.map (domainOuter e w)) (c.pairValues L J f.val) g
      (c.pairValues L (J.comp ((e.act τ).action r.m⁻¹))
        (liftOuter e T (c.compatible_none none _) f).val g) := by
  refine r.paired_aux _ hT hμ L J (e.left τ ν₀ none f) _ ?_ g
  intro z
  simp only [pairValues, Outer.left_apply, mul_assoc, c.square, mul_one]

end WeylReflection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
