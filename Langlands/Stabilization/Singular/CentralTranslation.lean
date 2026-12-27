import Langlands.Stabilization.Singular.SingularPairing

/-! # Central translation of the nonabelian relative invariant -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality Endoscopy.TwistedConjugacy
set_option autoImplicit false
universe u

/-- In the local pairing a central multiple of a cocycle contributes the
product of the two values even when the centralizer is noncommutative. -/
def CentralTranslationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I)
    (a : Choice F I), IsEllipticChoice F K a →
    let A := CommAlgCat.of F K
    let j := affinePointsTarget a.torus.toGrp a.inclusion A
    let Γ := K ≃ₐ[F] K
    Subgroup.center (I.affinePoints A) ≤ j.range ∧
    ∀ (κ : fixedDual (fundamentalGroupGalois F I K hI))
      (z x y : Cocycle Γ (I.affinePoints A)) (hz : IsLocallyConstant z.val)
      (hx : IsLocallyConstant x.val) (hy : IsLocallyConstant y.val),
      (∀ σ, z.val σ ∈ Subgroup.center (I.affinePoints A)) →
      (∀ σ, y.val σ = z.val σ * x.val σ) →
      singularPairing F K I hI κ (lcClass y hy) =
        singularPairing F K I hI κ (lcClass z hz) * singularPairing F K I hI κ (lcClass x hx)

end Langlands.Stabilization.Singular
