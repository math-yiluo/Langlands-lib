import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCarrying
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSaturation

/-! # Returning the reverse Weyl integral to the original inducing space -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Filter
open scoped _root_.Topology

universe u v b d i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ σ' : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {ν ν' : P.ComplexDual} {η : Q.ComplexDual}

namespace Wall

/-- Identify equal targets without changing the operator on sections. -/
def identify (hσ : σ = σ') (hν : ν = ν') (A : (Ind Q τ η).IntertwiningMap (Ind P σ ν)) :
    (Ind Q τ η).IntertwiningMap (Ind P σ' ν') := hσ ▸ hν ▸ A

theorem identify_apply (hσ : σ = σ') (hν : ν = ν') (A : (Ind Q τ η).IntertwiningMap (Ind P σ ν))
    (D : Q.normalizedInductionSmooth τ η) : HEq (identify hσ hν A D).val (A D).val := by
  subst σ' ν'
  rfl

theorem CurveRegularity.identify {p p' : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
    {A : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
    (h : CurveRegularity A) (hσ : σ = σ') (hp : ∀ z, p z = p' z) :
    CurveRegularity (fun z => Wall.identify hσ (hp z) (A z)) := by
  have e := funext hp
  subst σ' p'
  exact h

theorem Along.identify {E : Type i} {π : E → ℂ} {l : Filter ℂ}
    {r r' : E → P.ComplexDual} {s : E → Q.ComplexDual}
    {p p' : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
    {J : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))}
    {A : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
    (h : Along π l J A) (hσ : σ = σ') (hr : ∀ t, r t = r' t) (hp : ∀ z, p z = p' z) :
    Along π l (fun t => Wall.identify hσ (hr t) (J t)) (fun z => Wall.identify hσ (hp z) (A z)) := by
  have er := funext hr
  have ep := funext hp
  subst σ' r' p'
  exact h

end Wall

namespace WeylLift

open Wall

variable (w : WeylLift P Q)

theorem inverse_act (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) :
    w.inverseLift.act (w.act σ) = σ := by
  cases σ with
  | mk E ρ hc =>
    unfold act HilbertRepresentation.comap
    congr 1
    ext m x
    exact congrArg (fun g => ρ g x) (w.levi.apply_symm_apply m)

theorem inverse_parameter (ν : P.ComplexDual) :
    w.inverseLift.parameter (w.parameter ν) = ν := w.parameterEquiv.symm_apply_apply ν

/-- The opposite integral, indexed by the original parameter and with target
exactly the original smooth induction. -/
def returning (A : w.inverseLift.Operator (w.act σ) (w.parameter ν)) :
    (Ind Q (w.act σ) (w.parameter ν)).IntertwiningMap (Ind P σ ν) :=
  identify (w.inverse_act σ) (w.inverse_parameter ν) A

theorem returning_apply (A : w.inverseLift.Operator (w.act σ) (w.parameter ν))
    (D : Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :
    (w.returning A D).val = (A D).val :=
  eq_of_heq (identify_apply (w.inverse_act σ) (w.inverse_parameter ν) A D)

variable [MeasurableSpace w.inverseLift.domain] {μ : Measure w.inverseLift.domain}
  (J : w.inverseLift.Continuation (w.act σ) μ) {p : ℂ → P.ComplexDual}
  (hσ : σ.IsUnitary) (hp : J.AdmissibleMap (fun z => w.parameter (p z)))

include hσ hp in
theorem curveRegularity_returning :
    CurveRegularity (fun z => w.returning (J.value (w.parameter (p z)))) :=
  (J.curveRegularity (fun g => hσ (w.levi g)) hp).identify (w.inverse_act σ)
    (fun z => w.inverse_parameter (p z))

include hp in
theorem along_returning {H : P.splitPart} (hw : w.inverseLift.HeightAlong (w.split.symm H))
    (he : ∀ z, p z H = z) (a : ℂ) :
    Along (P.wallEval H) (𝓝[≠] a)
      (fun ν => w.returning (J.saturatedValue (fun g => hσ (w.levi g)) hw (w.parameter ν)))
      (fun z => w.returning (J.value (w.parameter (p z)))) := by
  have h (ν : P.ComplexDual) : w.parameter (p (P.wallEval H ν)) (w.split.symm H) =
      w.parameter ν (w.split.symm H) := by
    change p (ν H) (w.split (w.split.symm H)) = ν (w.split (w.split.symm H))
    rw [w.split.apply_symm_apply, he]
  exact (J.saturatedValue_along (fun g => hσ (w.levi g)) hw hp (P.wallEval H) w.parameter h a).identify
    (w.inverse_act σ) w.inverse_parameter (fun z => w.inverse_parameter (p z))

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
