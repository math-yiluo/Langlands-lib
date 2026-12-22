import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactTest
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinedJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

/-! # Passing a local coefficient from a refined real induction to the original induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean MeasureTheory

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R}

section Transport

variable {δ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  {δ' : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {x y : Q.ComplexDual}
  (E : δ.Space ≃L[ℂ] δ'.Space)
  (hE : ∀ m v, E (δ.action m v) = δ'.action m (E v)) (hxy : x = y)

include hE hxy in
private theorem transport_mem (F : Q.normalizedInductionSmooth δ x) :
    (fun g => E (F.val g)) ∈ Q.normalizedInductionSmooth δ' y := by
  subst y
  constructor
  · obtain ⟨D, hd, hc, he⟩ := F.property.1
    refine ⟨fun l g => E (D l g), ?_, fun l => E.continuous.comp (hc l), ?_⟩
    · simp only [hd]
    · exact fun X l g => (E.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (he X l g)
  · intro g m X n
    dsimp only
    rw [F.property.2, map_smul]
    exact congrArg (_ • ·) (hE (Q.coverMIdHom m⁻¹) (F.val g))

/-- Transport between two descriptions of the target coefficient representation. -/
def transportTarget (hE : ∀ m v, E (δ.action m v) = δ'.action m (E v)) (hxy : x = y) :
    (Ind Q δ x).IntertwiningMap (Ind Q δ' y) where
  toLinearMap :=
    { toFun := fun F => ⟨_, transport_mem E hE hxy F⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add E _ _)
      map_smul' := fun z _ => Subtype.ext (funext fun _ => map_smul E z _) }
  isIntertwining' _ := rfl

theorem transportTarget_apply (F : Q.normalizedInductionSmooth δ x) (g : G) :
    (transportTarget E hE hxy F).val g = E (F.val g) := rfl

end Transport

namespace WeylLift

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {w : WeylLift P Q} {W : WeylLift (P.refinement A) (Q.refinement B)}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  {α : A.ComplexDual} {β : B.ComplexDual} {x : P.ComplexDual}
  {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ρ : Measure K}

/-- Tests on the inducing spaces alone. The target implication is only required
on smooth vectors. The algebraic dual on the whole space can extend a distribution. -/
structure InducingTests (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup)
    (υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup) (β : B.ComplexDual)
    (E : τ.Space ≃L[ℂ] υ.Space) (ρ : Measure K)
    (ω' : Module.Dual ℂ (w.act σ).Space) (Λ' : Module.Dual ℂ (B.normalizedInductionSmooth υ β)) where
  I : Type v
  m : K → Q.zeroLeviSubgroup
  continuous : Continuous m
  compact : ∀ k, (m k : G) ∈ R.maximalCompact
  t : I → K → τ.Space →L[ℂ] ℂ
  cont : ∀ i, Continuous (t i)
  bound : ∀ i, Integrable (fun k => ‖t i k‖) ρ
  L : I → σ.Space →L[ℂ] ℂ
  detect : ∀ v ∈ smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet,
    ∀ f : B.normalizedInductionSmooth υ β,
      (∀ i, (∫ k, t i k (E.symm (f.val (m k))) ∂ρ) = L i v) → Λ' f = ω' v

variable {ω : Module.Dual ℂ σ.Space} {Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α)}
  {ω' : Module.Dual ℂ (w.act σ).Space} {Λ' : Module.Dual ℂ (B.normalizedInductionSmooth υ β)}
  {E : τ.Space ≃L[ℂ] υ.Space}

/-- Lift source sections by the inducing comparison, preserving the inducing
Whittaker form and giving all the chosen compact coefficients on the Levi. -/
def InducingTests.Lifts (a : w.InducingTests σ τ υ β E ρ ω' Λ') (x : P.ComplexDual)
    (ω : Module.Dual ℂ σ.Space) (Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α)) : Prop :=
  ∀ F : P.normalizedInductionSmooth σ x, ∃ H : refinedSource τ α x,
    (∀ g, Λ (ParabolicPair.levelSection τ α x g H) = ω (F.val g)) ∧
    ∀ i g, (∫ k, a.t i k (H.val (g * (w.levi (a.m k) : G))) ∂ρ) = a.L i (F.val g)

variable [SFinite ρ] [MeasurableSpace G] [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace W.domain] [BorelSpace W.domain] {μ : Measure w.domain} [SFinite μ]
  {ξ : Measure W.domain} {U : Subgroup G} {χ : U →* ℂˣ} {c c' : JacquetCell U}
  {J : w.Operator σ x}
  {T : W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)}
  {Ω : ∀ y, Whittaker.functionals U χ (Ind P σ y)}
  {Ω' : ∀ y, Whittaker.functionals U χ (Ind Q (w.act σ) y)}
  {Ψ : ∀ y, Whittaker.functionals U χ (Ind (P.refinement A) (P.refinementCoefficient A τ)
    (P.parabolicRefinementParameter A α y))}
  {Ψ' : ∀ y, Whittaker.functionals U χ (Ind (Q.refinement B) (Q.refinementCoefficient B υ)
    (Q.parabolicRefinementParameter B β y))}
  (p : w.Projection W) (a : w.InducingTests σ τ υ β E ρ ω' Λ')
  (hE : ∀ m v, E ((W.act (P.refinementCoefficient A τ)).action m v) =
    (Q.refinementCoefficient B υ).action m (E v))
  (hx : W.parameter (P.parabolicRefinementParameter A α x) =
    Q.parabolicRefinementParameter B β (w.parameter x))

set_option maxHeartbeats 600000 in
/-- A product of coefficients on a refined induction gives a single step
on the original induction. The scalar comparison is stated separately. -/
theorem Projection.reduction (hμ : w.MeasureLaw μ) (hp : MeasurePreserving p.push μ ξ)
    (hτ : (P.refinementCoefficient A τ).IsUnitary)
    (hw : Integrable (W.weight (P.parabolicRefinementParameter A α x)) ξ)
    (hJ : w.Realizes μ J) (hT : W.Realizes ξ T)
    (hΩ : EntireJacquet c χ σ ω Ω) (hΩ' : EntireJacquet c' χ (w.act σ) ω' Ω')
    (hΨ : RefinedJacquet c χ τ α Λ Ψ) (hΨ' : RefinedJacquet c' χ υ β Λ' Ψ')
    (hl : a.Lifts x ω Λ) {ι κ : Type*} {C : ι → ℂ} {D : κ → ℂ} {l : List κ}
    (i : ι) (hscalar : C i = (l.map D).prod)
    (red : Reduction χ D W (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x) T
      (Ψ x) (Whittaker.functionalsComap (transportTarget E hE hx) (Ψ' (w.parameter x))) l) :
    Reduction χ C w σ x J (Ω x) (Ω' (w.parameter x)) [i] := by
  refine .single i μ hJ fun F => ?_
  obtain ⟨H, hH, ht⟩ := hl F
  let H' := transportTarget (δ' := Q.refinementCoefficient B υ) E hE hx (T H)
  have he (g : G) : Λ' (ParabolicPair.levelSection υ β (w.parameter x) g H') =
      ω' ((J F).val g) := by
    refine a.detect _ (smooth_eval (J F) g) _ fun j => ?_
    refine (integral_congr_ae ?_).trans (p.test hμ hp hτ hw hJ hT a.m a.continuous a.compact
      (a.t j) (a.cont j) (a.bound j) (a.L j) (ht j) g)
    filter_upwards with k
    exact congrArg (a.t j k) (E.symm_apply_apply ((T H).val (g * (a.m k : G))))
  rw [hscalar, ← hΨ'.compare hΩ' (J F) H' he, ← hΨ.compare hΩ F H hH]
  exact red.coefficient H

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
