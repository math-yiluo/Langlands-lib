import Langlands.Stabilization.Local.Weighted.ArthurResidualStatement
import Langlands.LocalField.CharZeroPadicRealization

/-! # Root characters from the actual heights in the perturbation chart -/

noncomputable section
open Filter Topology Classical Langlands.CharZeroLocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Recover the split root characters linearly and apply the ordinary
root bounds to the point comparison in II.1.5. -/
def ArthurCharacterLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p),
    let U := (restrictedRoots A.a A.R).erase 0
    (∃ Φ : A.a →ₗ[ℝ] (A.T → ℝ), ∀ α ∈ U, Φ α = fun i => (A.D.χ α i : ℝ)) ∧
    (∀ α ∈ U, A.D.χ α ≠ 0 ∧
      ∀ n : ℕ, n • α ∈ U → n ≤ 6 ∧ A.D.χ (n • α) = n • A.D.χ α) ∧
    ∀ (Q : ArthurCorrection A.jordan A.R A.a)
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (j : a →ₗ[ℝ] A.E),
      IsRootSet R → IsLeviSpace R a → Function.Injective j →
      Q.roots = ((restrictedRoots a R).erase 0).image j →
      IndivisibleSystem Q.roots (indivisibleRoots Q.roots) ∧
      (6 < residueChar F →
        let l := 𝓝[A.directions] (1 : Torus F A.T)
        let J := A.D.arthurSum A.jordan Q A.C A.measure X.D.ω
        ArthurBalance A Q ∧
        (∀ᶠ t in l, ∀ f, correctedSum A.R A.a (A.modifiedFamily Q) (A.level f) t = J f t) ∧
        ∀ f, A.modifiedValue Q f = A.D.arthurWeightedJ A.jordan Q A.C A.measure X.D.ω f ∧
          (A.Converges Q → Tendsto (J f) l (𝓝 (A.modifiedValue Q f))))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurCharacterLaws
