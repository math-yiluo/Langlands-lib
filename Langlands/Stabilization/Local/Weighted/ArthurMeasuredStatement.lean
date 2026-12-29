import Langlands.Stabilization.Local.Weighted.ArthurResidualStatement
import Langlands.Stabilization.Local.Weighted.ArthurStableStatement
import Langlands.Stabilization.Local.TwistedGeometric

/-! # Comparing stable equations on measured geometric distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local GMFamily Twisted Endoscopy.Weighted.OrbitalGerm
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
  (Q : ArthurCorrection A.jordan A.R A.a)

/-- The difference of the point limits with their original normalizations. -/
def arthurDifference (f : X.tests.Test) : ℂ :=
  A.modifiedValue Q f - A.D.arthurWeightedJ A.jordan Q A.C A.measure X.D.ω f

/-- Insert the fixed residual family before taking the regular value
of each coefficient, and subtract the unmodified coefficient. -/
def residualSum (f : X.tests.Test) (t : Torus F A.T) : ℂ :=
  let I := indivisibleRoots ((restrictedRoots A.a A.R).erase 0)
  let d := exponentDifference A.D A.jordan Q (splitAt A.D A.jordan Q)
  let c := correctionFamily A.a d (multiplicityBase A.a F I)
  let r := A.D.arthurFamily Q t
  ∑ k : leviSpaces A.R A.a,
    (leviCorrection A.R A.a k.val (familyMul A.a c r) - leviCorrection A.R A.a k.val r) *
      A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t k

end

def ArthurMeasuredLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)
    (g : N) (t : LocalTriplet (G g)), (G g).α = Iso.refl _ → M.α = Iso.refl _ →
    ∀ (S : StableInputs t (L g)) (B : LocalSystemB (G g))
      (H : Submodule ℂ (Dist M.tests)) (V : ArthurStableData S),
    let A := fun p => D.A p g
    let Q := fun p => D.Q p g
    let U := S.invariant B.unit
    let W := S.integral B.unit
    let Δ := fun (u : rationalPoints M.G →₀ ℂ) (f : (G g).tests.Test) =>
      ∑ p ∈ u.support, u p * arthurDifference (A p) (Q p) f
    P.Presentation → U.J = P.weighted g →
    (∀ p f, let a := A p
            Tendsto (a.D.arthurSum a.jordan (Q p) a.C a.measure (G g).D.ω f)
              (𝓝[a.directions] 1) (𝓝 (V.invariant.J (P.generator p) f))) →
    (∀ p, let a := A p
          let q := Q p
          let R := (restrictedRoots a.a a.R).erase 0
          (ArthurBalance a q → ∀ f, arthurDifference a q f = 0) ∧
          (IndivisibleSystem q.roots (indivisibleRoots q.roots) →
            (∀ α ∈ indivisibleRoots R, ∀ n : ℕ, 0 < n → n • α ∈ R →
              a.D.χ (n • α) = n • a.D.χ α) →
            ∀ f, Tendsto (residualSum a q f) (𝓝[a.directions] 1)
              (𝓝 (arthurDifference a q f)))) ∧
    (∀ u f, U.J (P.combine u) f - V.invariant.J (P.combine u) f = Δ u f) ∧
    ∀ I E, V.Equations H I E →
    (∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ u, P.combine u = ⟨δ.val, δ.property.1⟩ →
      ∀ f, let x := (G g).tests.classOf f
           let v : sourceGeom M := ⟨δ.val, δ.property.1⟩
           W δ.val x - E δ.val x = Δ u f -
             ((∑ l, U.lower l v (U.φ l f)) -
              ∑ k, V.invariant.lower k v (V.invariant.φ k f)) -
             ((ArthurStableData.common S B).properSum δ x - V.properSum δ x)) ∧
    (V.Matched B H → V.ProperLevis B H →
      (MeasuredAgreement M (G g) (H ⊓ stableSourceGeom M S.levi) W E ↔
        ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ u,
          P.combine u = ⟨δ.val, δ.property.1⟩ → ∀ f, Δ u f = 0) ∧
      ((∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∃ O,
        Carried (M := M) ⟨δ.val, δ.property.1⟩ O ∧
          ∀ p ∈ closure O, ArthurBalance (A p) (Q p)) →
        MeasuredAgreement M (G g) (H ⊓ stableSourceGeom M S.levi) W E))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurMeasuredLaws
