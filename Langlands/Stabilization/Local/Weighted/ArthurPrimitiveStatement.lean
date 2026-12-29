import Langlands.Stabilization.Local.Weighted.ArthurExceptionalStatement

/-! # The residual vector in terms of Arthur's primitive rank-one tests -/

noncomputable section
open Classical Langlands.CharZeroLocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local GMFamily Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Realize a centralizer root set by restricting to a Levi flat and
embedding the result in the common real space. -/
def RealizedCentralizerRoots {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset V) : Prop :=
  ∃ (E : Type v) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (R : Finset E) (a : Submodule ℝ E) (j : a →ₗ[ℝ] V),
    IsRootSet R ∧ IsLeviSpace R a ∧ Function.Injective j ∧
    S = ((restrictedRoots a R).erase 0).image j

/-- The two possible orders of nontrivial prime powers on a string
of length at most six. The rank-one function vanishes off the roots. -/
def primePowerTerms {V : Type w} [NormedAddCommGroup V] (p : ℕ) (r : V → V) (β : V) : V :=
  r (p • β) + r ((p ^ 2) • β)

/-- MW II.1.4(2) applied to the residual term of II.1.5. -/
def ArthurPrimitiveLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {x : rationalPoints M.G} (A : PointPerturbation.{w} L x)
    (Q : ArthurCorrection A.jordan A.R A.a),
    RealizedCentralizerRoots.{w,v} Q.roots →
    let U := (restrictedRoots A.a A.R).erase 0
    let I := indivisibleRoots U
    let D := indivisibleRoots Q.roots
    let d := exponentDifference A.D A.jordan Q (splitAt A.D A.jordan Q)
    let r := fun β => Q.rho β • Q.coroot β
    let v := fun α => ∑ β ∈ D with restrictedRoot A.a β ∈ positiveMultiples U α,
      restrictedRoot A.a (primePowerTerms (residueChar F) r β)
    IndivisibleSystem Q.roots D ∧
    (∀ α ∈ I, exceptionalVector (residueChar F) d α = v α) ∧
    (ArthurBalance A Q ↔ ∀ α ∈ I, v α = 0) ∧
    ((∀ β ∈ D, restrictedRoot A.a β ≠ 0 → residueChar F • β ∉ Q.roots) →
      ArthurBalance A Q)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RealizedCentralizerRoots
#check Langlands.Stabilization.Local.Weighted.primePowerTerms
#check Langlands.Stabilization.Local.Weighted.ArthurPrimitiveLaws
