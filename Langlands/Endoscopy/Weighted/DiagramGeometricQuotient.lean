import Langlands.Endoscopy.Weighted.DiagramQuotientDescent
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Integral cocharacters of the endoscopic quotient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison RealTorusSpace

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Pushforward along a torus map given over the geometric field. -/
def diagramPush (q : baseChanged F K T.toGrp ⟶ baseChanged F K U.toGrp) :=
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  cocharacterMapInt (A := B.obj T) (T := B.obj U) (Additive.ofMul q)

/-- Integral form of the geometric quotient. The image of `1 - α` can
fail to be saturated, but the period clears the whole discrepancy. -/
def DiagramGeometricQuotientStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))},
    IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (α : Aut T.toGrp) (n : ℕ), 0 < n → α ^ n = 1 →
    ∀ q : baseChanged F K T.toGrp ⟶ baseChanged F K U.toGrp,
    IsDiagramQuotient K α (diagramExtensionPoints q) →
    let τ := diagramPush ((GroupScheme.baseChange (algebraBaseMap F K)).map α.asIso.hom)
    let π := diagramPush q
    Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, n • x = y - τ y) ∧
      (∀ x, π x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ y, m • x = y - τ y)

end Langlands.Endoscopy.Weighted
