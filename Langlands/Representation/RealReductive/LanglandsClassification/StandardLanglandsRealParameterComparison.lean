import Langlands.Representation.RealReductive.LanglandsClassification.CommonLanglandsQuotientLeadingCoefficient
import Langlands.Representation.RealReductive.LanglandsClassification.InducedClosedChamberGrowthStatement
import Langlands.Representation.RealReductive.LanglandsClassification.RayExponentialNormalization
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-!
# Real parameter comparison for standard Langlands data

Growth on a closed minimal chamber compares the trace-dual vectors of the real
inducing parameters when the two inductions have a common irreducible quotient.
-/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Archimedean Topology
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

theorem normalizedRayExponent_eq (P : ParabolicPair R) (ν : P.ComplexDual)
    (H : P.splitPart) (t : ℝ) :
    (P.rho (t • H) : ℂ) - ν (t • H) = -(t : ℂ) * (ν H - (P.rho H : ℂ)) := by
  simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  ring

/-- In standard position, common quotients have the same real parameter
trace-dual vector if the vectors satisfy the indicated chamber and half-sum
conditions and the induced coefficients satisfy the closed-chamber bound. -/
def StandardLanglandsRealParameterComparisonStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  InducedClosedChamberGrowthStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' →
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y →
    ∀ (hStd : P.IsStandardIn P₀) (hStd' : P'.IsStandardIn P₀)
      (a : P.splitPart) (a' : P'.splitPart),
      (∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re) →
      (∀ X' : P'.splitPart, traceForm (a' : 𝔸) (X' : 𝔸) = (ν' X').re) →
      (∀ α ∈ P.positiveRoots, 0 < α a) → (∀ α' ∈ P'.positiveRoots, 0 < α' a') →
      let a₀ : P₀.splitPart := ⟨a, hStd.1 a.2⟩
      let a₀' : P₀.splitPart := ⟨a', hStd'.1 a'.2⟩
      (∀ α ∈ P₀.positiveRoots, 0 ≤ α a₀) → (∀ α ∈ P₀.positiveRoots, 0 ≤ α a₀') →
      P.rho a = P₀.rho a₀ → P'.rho a' = P₀.rho a₀' →
      (a : 𝔸) = (a' : 𝔸)

private theorem traceForm_self_le_of_commonLanglandsQuotient
    (hBasic : InductionBasicStatement.{u, v, w})
    (hIntertwining : TemperedOppositeIntertwiningStatement.{u, v, w} R)
    (hLimit : TemperedOppositeCoefficientLimitStatement.{u, v, w} R)
    (hGrowth : InducedClosedChamberGrowthStatement.{u, v, w} R)
    (hR : R.IsInnerType) (P₀ : ParabolicPair R) (hMin : P₀.IsMinimal)
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R)
    (hData : IsLanglandsData P σ ν) (hData' : IsLanglandsData P' σ' ν')
    (hQ : IsLanglandsQuotient P σ ν Y) (hQ' : IsLanglandsQuotient P' σ' ν' Y)
    (hStd : P.IsStandardIn P₀) (hStd' : P'.IsStandardIn P₀)
    (a : P.splitPart) (a' : P'.splitPart)
    (hDual : ∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re)
    (hDual' : ∀ X' : P'.splitPart, traceForm (a' : 𝔸) (X' : 𝔸) = (ν' X').re)
    (hOpen : ∀ α ∈ P.positiveRoots, 0 < α a)
    (hClosed : ∀ α ∈ P₀.positiveRoots, 0 ≤ α ⟨a, hStd.1 a.2⟩)
    (hRho : P.rho a = P₀.rho ⟨a, hStd.1 a.2⟩) :
    traceForm (a : 𝔸) (a : 𝔸) ≤ traceForm (a' : 𝔸) (a : 𝔸) := by
  let a₀ : P₀.splitPart := ⟨a, hStd.1 a.2⟩
  let π' := P'.normalizedInduction σ' ν'
  obtain ⟨x', y', b, z, _, _, ⟨m, hm⟩, hRay, _⟩ :=
    commonLanglandsQuotientLeadingCoefficient hBasic hIntertwining hLimit hR
      P σ ν P' σ' ν' Y hData hData' hQ hQ'
  let f : ℝ → ℂ := fun t =>
    @inner ℂ π'.Space _ y'.val (π'.action ((P.splitPartExp (t • a) : G) * (m : G)) x'.val)
  let p : ℂ := ν a - (P.rho a : ℂ)
  have hRayLimit : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * p) * f t)
      atTop (𝓝 ⟪z, σ.action m b⟫_ℂ) := by
    simpa only [f, p, normalizedRayExponent_eq] using hRay m a hOpen
  have hExp (t : ℝ) : (P₀.splitPartExp (t • a₀) : G) = (P.splitPartExp (t • a) : G) := by
    rw [P₀.coe_splitPartExp, P.coe_splitPartExp]
    rfl
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let q : ℂ := ((traceForm (a' : 𝔸) (a₀ : 𝔸) - P₀.rho a₀ + ε : ℝ) : ℂ)
  obtain ⟨C, hC⟩ :=
    hGrowth hR P₀ hMin P' σ' ν' hStd' hData' a' hDual' x' y' (m : G) a₀ hClosed ε hε
  have hBound : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖Complex.exp (-(t : ℂ) * q) * f t‖ ≤ C :=
    ⟨C, by simpa only [q, f, hExp] using hC⟩
  have hLe := (rayExponentialNormalization f p q _ hm hRayLimit).1 hBound
  change P.rho a = P₀.rho a₀ at hRho
  simp only [p, q, Complex.sub_re, Complex.ofReal_re, ← hDual a, hRho] at hLe
  change traceForm (a : 𝔸) (a : 𝔸) - P₀.rho a₀ ≤
    traceForm (a' : 𝔸) (a : 𝔸) - P₀.rho a₀ + ε at hLe
  linarith

theorem standardLanglandsRealParameterComparison :
    StandardLanglandsRealParameterComparisonStatement.{u, v, w} R := by
  intro hBasic hIntertwining hLimit hGrowth hR P₀ hMin P σ ν P' σ' ν' Y hData hData' hQ hQ'
    hStd hStd' a a' hDual hDual' hOpen hOpen'
  dsimp only
  intro hClosed hClosed' hRho hRho'
  have hForward := traceForm_self_le_of_commonLanglandsQuotient hBasic hIntertwining hLimit hGrowth
    hR P₀ hMin P σ ν P' σ' ν' Y hData hData' hQ hQ' hStd hStd' a a'
    hDual hDual' hOpen hClosed hRho
  have hReverse := traceForm_self_le_of_commonLanglandsQuotient hBasic hIntertwining hLimit hGrowth
    hR P₀ hMin P' σ' ν' P σ ν Y hData' hData hQ' hQ hStd' hStd a' a
    hDual' hDual hOpen' hClosed' hRho'
  by_contra hNe
  have hDifference : (a : 𝔸) - (a' : 𝔸) ∈ P₀.splitPart :=
    P₀.splitPart.sub_mem (hStd.1 a.2) (hStd'.1 a'.2)
  have hPos := P₀.traceForm_self_pos_of_mem hDifference (sub_ne_zero.mpr hNe)
  rw [traceForm_sub_left, traceForm_sub_right, traceForm_sub_right] at hPos
  linarith

end Langlands.RealReductive
