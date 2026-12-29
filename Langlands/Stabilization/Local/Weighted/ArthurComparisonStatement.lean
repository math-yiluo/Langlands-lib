import Langlands.Stabilization.Local.Weighted.ArthurPrimitiveStatement
import Langlands.Stabilization.Local.Weighted.ArthurMeasuredStatement

/-! # Stable comparison using only the primitive Arthur correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Classical Langlands.CharZeroLocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local GMFamily Twisted Endoscopy.Weighted.OrbitalGerm LocalField
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  {x : rationalPoints M.G} (A : PointPerturbation.{w} L x)
  (Q : ArthurCorrection A.jordan A.R A.a)

/-- The fixed family built from the primitive tests at the prime-power roots. -/
def primitiveFamily : Finset A.E → StrongDual ℝ A.a → ℂ :=
  let p := residueChar F
  let r := fun β => Q.rho β • Q.coroot β
  correctionFamily A.a (projectedRho A.a (indivisibleRoots Q.roots) (primePowerTerms p r))
    (fun _ => residueNormalizedAbsoluteValue F (p : F))

/-- Insert the fixed family into the original perturbation sum and subtract
the original sum at the same perturbation parameter. -/
def primitiveDefect (f : X.tests.Test) (t : Torus F A.T) : ℂ :=
  let r := A.D.arthurFamily Q t
  ∑ k : leviSpaces A.R A.a,
    (leviCorrection A.R A.a k.val (familyMul A.a (primitiveFamily A Q) r) -
      leviCorrection A.R A.a k.val r) *
      A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t k

end

/-- At `B = 1` compare the measured stable equations by a correction
computed solely from the original point integrals and rank-one tests. -/
def ArthurComparisonLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)
    (g : N) (t : LocalTriplet (G g)), (G g).α = Iso.refl _ → M.α = Iso.refl _ →
    ∀ (S : StableInputs t (L g)) (B : LocalSystemB (G g))
      (H : Submodule ℂ (Dist M.tests)) (V : ArthurStableData S),
    let A := fun x => D.A x g
    let Q := fun x => D.Q x g
    let l := fun x => 𝓝[(A x).directions] (1 : Torus F (A x).T)
    P.Presentation → (S.invariant B.unit).J = P.weighted g →
    (∀ x, RealizedCentralizerRoots.{w,v} (Q x).roots) →
    (∀ x f, let a := A x
            Tendsto (a.D.arthurSum a.jordan (Q x) a.C a.measure (G g).D.ω f)
              (l x) (𝓝 (V.invariant.J (P.generator x) f))) →
    (∀ x f, primitiveDefect (A x) (Q x) f = residualSum (A x) (Q x) f ∧
      Tendsto (primitiveDefect (A x) (Q x) f) (l x) (𝓝 (arthurDifference (A x) (Q x) f))) ∧
    ∀ I E, V.Equations H I E → V.Matched B H → V.ProperLevis B H →
      let W := H ⊓ stableSourceGeom M S.levi
      (MeasuredAgreement M (G g) W (S.integral B.unit) E ↔
        ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ u, P.combine u = ⟨δ.val, δ.property.1⟩ →
          ∀ f, ∑ x ∈ u.support, u x * limUnder (l x) (primitiveDefect (A x) (Q x) f) = 0) ∧
      ((∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∃ O,
        Carried (M := M) ⟨δ.val, δ.property.1⟩ O ∧ ∀ x ∈ closure O,
          ∀ β ∈ indivisibleRoots (Q x).roots, restrictedRoot (A x).a β ≠ 0 →
            residueChar F • β ∉ (Q x).roots) →
        MeasuredAgreement M (G g) W (S.integral B.unit) E)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.primitiveFamily
#check Langlands.Stabilization.Local.Weighted.primitiveDefect
#check Langlands.Stabilization.Local.Weighted.ArthurComparisonLaws
