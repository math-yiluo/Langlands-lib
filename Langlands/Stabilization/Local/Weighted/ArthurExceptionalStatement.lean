import Langlands.Stabilization.Local.Weighted.ArthurCharacterStatement

/-! # Exceptional multiples in the comparison with Arthur's normalization -/

noncomputable section
open Filter Topology Classical Langlands.CharZeroLocalField Langlands.LocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- The part of a restricted string contributing a nonunit multiplicity.
The vector `d` is evaluated at roots, with zero values at absent multiples. -/
def exceptionalVector {V : Type w} [NormedAddCommGroup V] (p : ℕ) (d : V → V) (α : V) : V :=
  if p = 2 then d (2 • α) + 2 • d (4 • α) + d (6 • α)
  else if p = 3 then d (3 • α) + d (6 • α)
  else if p = 5 then d (5 • α)
  else 0

/-- Exact small-prime residual vectors in II.1.5 and the resulting
criterion for equality of the two perturbation sums near one. -/
def ArthurExceptionalLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a),
    let U := (restrictedRoots A.a A.R).erase 0
    let I := indivisibleRoots U
    let d := exponentDifference A.D A.jordan Q (splitAt A.D A.jordan Q)
    let c := Real.log (residueNormalizedAbsoluteValue F (residueChar F : F))
    let v := exceptionalVector (residueChar F) d
    c ≠ 0 ∧
    (∀ α ∈ I, ∑ δ ∈ positiveMultiples U α,
      Real.log (multiplicityBase A.a F I δ) • d δ = c • v α) ∧
    (IndivisibleSystem Q.roots (indivisibleRoots Q.roots) →
      (ArthurBalance A Q ↔ ∀ α ∈ I, v α = 0) ∧
      ((∀ α ∈ I, v α = 0) →
        let l := 𝓝[A.directions] (1 : Torus F A.T)
        let J := A.D.arthurSum A.jordan Q A.C A.measure X.D.ω
        (∀ᶠ t in l, ∀ f, correctedSum A.R A.a (A.modifiedFamily Q) (A.level f) t = J f t) ∧
        ∀ f, A.modifiedValue Q f = A.D.arthurWeightedJ A.jordan Q A.C A.measure X.D.ω f ∧
          (A.Converges Q → Tendsto (J f) l (𝓝 (A.modifiedValue Q f)))))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.exceptionalVector
#check Langlands.Stabilization.Local.Weighted.ArthurExceptionalLaws
