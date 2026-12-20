import Langlands.Endoscopy.LocalDuality.Splitting
import Langlands.GroupScheme.Torus.WeilRestrictionGaloisPoints
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne

/-! # The norm connecting homomorphism on geometric points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LocalDuality

open GroupScheme TwistedConjugacy

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- First cohomology of the actual norm-one torus, using locally constant cocycles. -/
abbrev NormOneH1 (F E K : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] :=
  TorusH1 F K (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

/-- The connecting class of `t` is represented by `σ ↦ w⁻¹ σ(w)` for a geometric
Weil-restriction point `w` of norm `t`. -/
def IsNormBoundary (F E K : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] (t : Fˣ) (c : NormOneH1 F E K) : Prop :=
  let A := CommRingCat.of F
  let R := CommAlgCat.of F K
  let T := WeilGm.normOne A E
  let W := WeilGm.groupScheme A E
  ∃ w : affinePoints W R,
    Langlands.Algebra.tensorNormUnits F E K (WeilGm.affineUnitsEquiv A E R w) =
      Units.map (algebraMap F K).toMonoidHom t ∧
    ∃ z : Cocycle (K ≃ₐ[F] K) (affinePoints T R), IsLocallyConstant z.val ∧
      Quotient.mk _ z = c.val ∧ ∀ σ,
        affinePointsTarget T (WeilGm.normOneι A E) R (z.val σ) = w⁻¹ * (σ • w)

/-- The geometric norm boundary identifies the quotient by rational norms with H¹. -/
def NormBoundaryStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] [IsSepClosure F K],
    letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).comm
    ∃! e : (Fˣ ⧸ (Units.map (Algebra.norm F (S := E))).range) ≃* NormOneH1 F E K,
      ∀ (t : Fˣ) (c : NormOneH1 F E K), e (QuotientGroup.mk t) = c ↔ IsNormBoundary F E K t c

end Langlands.Endoscopy.LocalDuality
