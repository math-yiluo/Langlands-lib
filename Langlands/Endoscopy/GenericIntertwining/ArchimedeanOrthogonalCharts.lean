import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReflection
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentRealization
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTopology

/-! Two smooth charts and the determinant-minus-one lift in the matrix groups. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura SmoothModel MeasureTheory
open scoped _root_.Matrix

universe v b
variable (m : ℕ) (split : Bool) (K : Type v) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- The charts use all the determinant-one points and the fixed middle reflection. -/
def evenCharts : Component (evenSO m split K) (evenO m split K) where
  inc := specialIncl m split K
  embedding := (evenInclusion m split K hp).embedding
  ε := epsilon m split K
  square := epsilon_square m split K
  outside := epsilon_outside m split K
  cover := epsilon_cover m split K
  τ := epsilonTwist m split K
  conj := epsilon_conj m split K

local notation "C" => evenCharts m split K hp
local notation "R" => IsometryModel.full (evenModel m split K hp)

theorem evenRealized : (C).Realized (specialGroup _ (evenModel m split K hp) rfl) R :=
  ⟨(evenInclusion m split K hp).units, (evenInclusion m split K hp).dagger,
    (compactEpsilon m split K hp).property⟩

theorem realCharts :
    (evenCharts m split ℝ (isPositive_ofStar_realMatrix _)).Realized
      (specialReal m split) (orthogonalReal m split) :=
  evenRealized m split ℝ (isPositive_ofStar_realMatrix _)

theorem complexCharts :
    (evenCharts m true ℂ (isPositive_ofStar_complexMatrix _)).Realized
      (specialComplex m) (orthogonalComplex m) :=
  evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)

theorem det_inc (x : (evenSO m split K)) : ((C).inc x).val.val.det = 1 :=
  congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)

theorem det_inc_reflection (x : (evenSO m split K)) : ((C).inc x * (C).ε).val.val.det = -1 := by
  change (((C).inc x).val.val * (reflection m split K).val).det = -1
  rw [Matrix.det_mul, reflection_det, det_inc, one_mul]

variable (P Q : ParabolicPair (specialGroup _ (evenModel m split K hp) rfl)) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (D : Option (σ.Space →L[ℂ] σ.Space))

/-- The involution pulls inducing data back from the original pair. -/
def evenOuter : (C).Outer P (epsilonPair m split K hp P) := (evenRealized m split K hp).outer P

/-- Full smooth normalized sections, using the ambient group exponential. -/
theorem even_section_iff (F : (evenO m split K) → σ.Space) :
    F ∈ (C).induced P σ ν D ↔ IsSmoothAlong ((R).coverOneParameter (MonoidHom.id (evenO m split K))) F ∧
      (∀ (g : (evenO m split K)) (a : P.coverM (MonoidHom.id (evenSO m split K))) (X : P.splitPart) (n : P.coverN (MonoidHom.id (evenSO m split K))),
        F (g * (C).inc a * (C).inc (P.coverA (MonoidHom.id (evenSO m split K)) X) * (C).inc n) =
          Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action (P.coverMIdHom a⁻¹) (F g)) ∧
      ∀ g, ∀ B ∈ D, F (g * epsilon m split K) = B (F g) := by
  exact ((C).mem_induced_iff P σ ν D F).trans
    (and_congr ((evenRealized m split K hp).smooth_iff F) Iff.rfl)

/-- In the stable case the split pullback is the adjoint of the middle reflection. -/
theorem even_flat (h : (C).ε ∈ ((evenInclusion m split K hp).ambient P).parabolicSubgroup)
    (B : σ.Space →L[ℂ] σ.Space) (hB : Function.Involutive B)
    (hM : ∀ a v, B (σ.action (((evenRealized m split K hp).selfOuter P h).levi a) v) =
      σ.action a (B v))
    (hν : ∀ X Y : P.splitPart, (Y : evenMat m K) = (R).ad (C).ε X → ν Y = ν X) :
    (C).FlatAt σ (some B) ν := by
  let e := (evenRealized m split K hp).selfOuter P h
  apply e.flatAt hB hM
  exact LinearMap.ext fun X => hν X (e.split X) ((evenRealized m split K hp).selfOuter_split P h X)

theorem even_weyl_cases {g : (evenO m split K)} (hg : P.splitPart.map ((R).ad g) = Q.splitPart) :
    (g.val.val.det = 1 ∧ ∃ w : WeylLift P Q, g = (C).inc w.rep ∧
      ∀ X, (w.split X : evenMat m K) = (R).ad g⁻¹ X) ∨
    (g.val.val.det = -1 ∧ ∃ w : WeylLift (epsilonPair m split K hp P) Q,
      g = (C).inc w.rep * (C).ε ∧
      ∀ X, ((evenOuter m split K hp P).split (w.split X) : evenMat m K) = (R).ad g⁻¹ X) := by
  rcases (evenRealized m split K hp).weyl_cases P Q hg with ⟨w,rfl,hw⟩ | ⟨w,rfl,hw⟩
  · exact Or.inl ⟨det_inc m split K hp _, w, rfl, hw⟩
  · exact Or.inr ⟨det_inc_reflection m split K hp _, w, rfl, hw⟩

local notation "e" => evenOuter m split K hp P

/-- Push the SO quotient measure along the reflected Weyl-domain homeomorphism. -/
theorem even_negative_integral (w : WeylLift (epsilonPair m split K hp P) Q)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient ((radical P).map (C).inc) ((radical Q).map (C).inc) ((C).inc w.rep * (C).ε))]
    [BorelSpace (WeylQuotient ((radical P).map (C).inc) ((radical Q).map (C).inc) ((C).inc w.rep * (C).ε))]
    {μ : Measure w.domain} {T : w.Operator ((e).act σ) ((e).parameter ν)} (hT : w.Realizes μ T)
    {D' : Option (σ.Space →L[ℂ] σ.Space)} (h : (C).Compatible D D' T.toLinearMap)
    (F : (C).induced P σ ν D) (g : (evenO m split K)) :
    Component.IntegralAt ((radical P).map (C).inc) ((radical Q).map (C).inc) ((C).inc w.rep * (C).ε)
      (μ.map (Component.domainOuter e w)) F.val g ((Component.liftOuter e T h F).val g) :=
  Component.integral_liftOuter e hT h F g

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
