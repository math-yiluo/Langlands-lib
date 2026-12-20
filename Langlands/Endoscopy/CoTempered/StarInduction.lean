import Langlands.Endoscopy.CoTempered.FirstDerivative
import Langlands.Endoscopy.CoTempered.MainDiagram
import Langlands.Endoscopy.CoTempered.StarScalar

/-! # Induction on the degree of the co-tempered inducing parameter -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.LocalFactor.CommonClosure
universe u g r i o w v j

namespace StarCaseData
variable {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W)

/-- Parabolics of the inducing group, over the field used in the factors. -/
abbrev Parabolics :=
  letI := (fieldData X.D.factors.F X.D.factors.E).topology
  ClassicalParabolics X.D.factors.E.field X.D.G₀

/-- The initial case of §7.3. -/
def Almost (P : X.Parabolics) : Prop :=
  letI := (fieldData X.D.factors.F X.D.factors.E).topology
  IsAlmostSupercuspidal P X.D.π₀

/-- The derivative realization for Lemma 7.2.3 and the comparison of
the two pairings on the blocks of the inducing parameter. -/
def Derivatives [DecidableEq W] (P : X.Parabolics) : Prop :=
  letI := (fieldData X.D.factors.F X.D.factors.E).topology
  ∃ (S : DerivativeSystem.{w,v} W) (σ : S.Rep),
    S.Criterion ∧ Nonempty (FirstWitnessRealization X X.D.factors.E.field P S σ) ∧
    ∀ ρ l, (ρ, l) ∈ X.φ₀ → X.p₀ ρ l = correction X.φ₀ ρ l * S.gen σ ρ l

/-- A reduction within the co-tempered family, allowing the degree-zero
endpoint with Arthur length one even when no presentation exists there. -/
def Smaller {I : Type j} (family : I → StarCaseData.{u,g,r,i,o,w} W) : Prop :=
  ∃ Y : StarData.{u,g,r,i,o}, Y.factors.n < X.D.factors.n ∧
    (Y.Equation → X.D.Equation) ∧
    ((∃ k, Y = (family k).D) ∨
      (Y.b = 1 ∧ Y.factors.n = 0 ∧ Y.ambient = Y.residual ∧ HEq Y.su Y.eτ))

/-- In case (c) the new parameter need not be co-tempered. The scalar
on the smaller induction comes from the mixed local intertwining relation. -/
def MixedStep : Prop :=
  ∃ (Y : StarData.{u,g,r,i,o}) (M : StarMaps Y), Y.factors.n < X.D.factors.n ∧
    M.Specialization ∧ MainDiagram.Commutes M.top M.paired M.vertical Y.factors.ratio ∧
    M.Acts ∧ (Y.Equation → X.D.Equation)

end StarCaseData

/-- Conditional form of the induction in §7.2–6. The family indexes the
good-parity instances, including any choices needed for their realizations. -/
def StarInductionStatement : Prop :=
  StarChainStatement.{w,v} → StarScalarStatement.{u,g,r,i,o} →
  (∀ Y : StarData.{u,g,r,i,o}, Y.b = 1 → Y.factors.n = 0 →
    Y.ambient = Y.residual → HEq Y.su Y.eτ → Y.Equation) →
  ∀ {W : Type w} [DecidableEq W] {I : Type j} (X : I → StarCaseData.{u,g,r,i,o,w} W)
    (P : ∀ k, (X k).Parabolics),
    (∀ k, (X k).Almost (P k) → (X k).D.Equation) →
    (∀ k, ¬ (X k).Almost (P k) → StarCaseData.Derivatives.{u,g,r,i,o,w,v} (X k) (P k)) →
    (∀ k, ¬ (X k).Almost (P k) → ∀ C : StarChain (X k).φ₀ (X k).p₀,
      C.CaseA → (X k).Smaller X) →
    (∀ k, ¬ (X k).Almost (P k) → ∀ C : StarChain (X k).φ₀ (X k).p₀,
      C.CaseB → (X k).Smaller X) →
    (∀ k, ¬ (X k).Almost (P k) → ∀ C : StarChain (X k).φ₀ (X k).p₀,
      C.CaseC → (X k).MixedStep) →
    ∀ k, (X k).D.Equation

end Langlands.Endoscopy.CoTempered
