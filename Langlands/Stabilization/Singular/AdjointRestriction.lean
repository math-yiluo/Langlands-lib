import Langlands.Stabilization.Singular.SingularAdjoint

/-! # Computing the adjoint character on an auxiliary torus orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
  Endoscopy.StableOrbit Endoscopy.Weighted Endoscopy.Weighted.LieOrbitFactor
set_option autoImplicit false
universe u v w

/-- Realize the cosets of the elliptic torus in the geometric group as
translates of its underlying set. Its Tate character gives precisely the
singular adjoint character on every lift. -/
def AdjointRestrictionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I)
    (a : Choice F I), IsEllipticChoice F K a →
    let Γ := K ≃ₐ[F] K
    let A := CommAlgCat.of F K
    ∀ (S : Type v) [Group S] [MulDistribMulAction Γ S] (V : Type w)
      [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
      (x : MulAction.fixedPoints Γ V) (hc : Subgroup.center S ≤ isotropy S x)
      (h : ∀ g : S, IsLocallyConstant (fun σ : Γ => σ • g))
      (e : isotropy S x ≃* I.affinePoints A) (he : ∀ (σ : Γ) z, e (σ • z) = σ • e z)
      (κ : fixedDual (fundamentalGroupGalois F I K hI)),
      let j := (isotropy S x).subtype.comp (e.symm.toMonoidHom.comp
        (affinePointsTarget a.torus.toGrp a.inclusion A))
      ∃ hd : SMulDistribClass Γ S (Set S),
      letI := hd
      ∃ (y : MulAction.fixedPoints Γ (Set S)) (hy : Subgroup.center S ≤ isotropy S y)
        (d : LieOrbitFactor S y (affinePoints a.torus.toGrp A)),
        y.val = (j.range : Set S) ∧ (∀ b : isotropy S y, j (d.e b) = b.val) ∧
        d.χ = descendedTate F K a.torus a.isMaximal.1
          (fixedCentreRestriction F K a.torus a.isMaximal.1 I hI a.inclusion κ) ∧
        ∀ t : adjointLifts Γ S, d.adjointCharacter hy t = singularPairing F K I hI κ
          (mapContinuousH1 e.toMonoidHom he (invariant S x h (liftTransporter hc t)))

end Langlands.Stabilization.Singular
