import Langlands.Stabilization.Local.Weighted.ModifiedIntegralStatement
import Langlands.Stabilization.Local.TwistedSingular

/-! # Arthur comparison on every Levi in the perturbation sum -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open Langlands.LocalField
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- Vanishing of the residual logarithmic vector on each restricted ray,
or the reduced centralizer case where no splitting is necessary. -/
def ArthurBalance {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a) : Prop :=
  let U := (restrictedRoots A.a A.R).erase 0
  let I := indivisibleRoots U
  let d := exponentDifference A.D A.jordan Q (splitAt A.D A.jordan Q)
  indivisibleRoots Q.roots = Q.roots ∨
    IndivisibleSystem Q.roots (indivisibleRoots Q.roots) ∧
    (∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ U → A.D.χ (n • α) = n • A.D.χ α) ∧
    ∀ α ∈ I, ∑ δ ∈ positiveMultiples U α,
      Real.log (multiplicityBase A.a F I δ) • d δ = 0

def ArthurResidualLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a),
    let U := (restrictedRoots A.a A.R).erase 0
    let I := indivisibleRoots U
    let d := exponentDifference A.D A.jordan Q (splitAt A.D A.jordan Q)
    let c := correctionFamily A.a d (multiplicityBase A.a F I)
    let l := 𝓝[A.directions] (1 : Torus F A.T)
    let W := fun f => correctedSum A.R A.a (A.modifiedFamily Q) (A.level f)
    let J := A.D.arthurSum A.jordan Q A.C A.measure X.D.ω
    (IndivisibleSystem Q.roots (indivisibleRoots Q.roots) →
      (∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ U → A.D.χ (n • α) = n • A.D.χ α) →
      (∀ᶠ t in l, ∀ K ∈ leviSpaces A.R A.a,
        leviCorrection A.R A.a K (A.modifiedFamily Q t) =
        leviCorrection A.R A.a K (familyMul A.a c (A.D.arthurFamily Q t))) ∧
      ((∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ U →
        residueNormalizedAbsoluteValue F (n : F) = 1) → ArthurBalance A Q)) ∧
    (ArthurBalance A Q →
      (∀ᶠ t in l, ∀ f, W f t = J f t) ∧
      ∀ f, A.modifiedValue Q f = A.D.arthurWeightedJ A.jordan Q A.C A.measure X.D.ω f ∧
        (A.Converges Q → Tendsto (J f) l (𝓝 (A.modifiedValue Q f))))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurResidualLaws
