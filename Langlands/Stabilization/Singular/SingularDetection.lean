import Langlands.Stabilization.Singular.AdjointRestriction
import Langlands.Endoscopy.Weighted.LieIntegralDetection

/-! # Detecting a singular weight on an integral adjoint torus element -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality Endoscopy.StableOrbit Endoscopy.Weighted
open Endoscopy Endoscopy.Nonstandard Endoscopy.ConnectedCentreDatum
open LieOrbitFactor LieTorusTwist LieLatticePoints
open Langlands.Ngo Ramification.Local Multiplicative
set_option autoImplicit false
universe u v w i j

/-- A ramified Weyl action in matching coordinates produces a lift whose
root values are units and whose singular weight is nontrivial. -/
def SingularDetectionStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] [Field K] [Algebra F K] [IsSepClosure F K] [Algebra E K]
    [IsScalarTower F E K] (O : LocalField.TopologicalData F E)
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I)
    (a : Choice F I), IsEllipticChoice F K a →
    let Γ := K ≃ₐ[F] K
    let R := CommAlgCat.of F K
    ∀ (S : Type v) [Group S] [MulDistribMulAction Γ S] (V : Type w)
      [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
      (x : MulAction.fixedPoints Γ V) (hc : Subgroup.center S ≤ isotropy S x)
      (h : ∀ g : S, IsLocallyConstant (fun σ : Γ => σ • g))
      (e : isotropy S x ≃* I.affinePoints R) (he : ∀ (σ : Γ) z, e (σ • z) = σ • e z)
      (κ : fixedDual (fundamentalGroupGalois F I K hI)),
      let T := a.torus
      let inc := (isotropy S x).subtype.comp (e.symm.toMonoidHom.comp
        (affinePointsTarget T.toGrp a.inclusion R))
      ∀ (D : BasedDatum.{i,j,j}) (A : LieTorusTwist D (E ≃ₐ[F] E))
        (hE : IsSplitTorus (baseChanged F E T).toGrp)
        (ident : D.Y ≃+ latticeRepresentation F E T)
        (ht : ∀ g y, ident (A.original g y) = (latticeRepresentation F E T).ρ g (ident y)),
        let π := galoisMap F E K
        let χ := A.chart T (lieSplitOver T hE K) (extendIdentification T hE ident K)
        let s := (A.dualEquiv T hE ident ht K).symm
          (fixedCentreRestriction F K T a.isMaximal.1 I hI a.inclusion κ)
        ∀ (pin : LieLatticePoints π K A.pinned.weights →* S),
        (∀ (τ : Γ) p, pin (τ • p) = τ • pin p) →
        (∀ p, (∀ q : Q D, coords π K A.pinned.weights p (ofAdd q.val) = 1) →
          pin p ∈ Subgroup.center S ∧ ∃ b, inc b = pin p ∧
            coords π K A.weights (χ b) = coords π K A.pinned.weights p) →
        (∀ g : inertia O F, A.pin g.val = 1) →
        ∀ σ : inertia O F, (∀ w : D.datum.weylGroup,
          (∀ y, A.original σ.val⁻¹ y = w.val.coweightMap y) → w ∉ dualRootWeyl D s.val) →
        ∃ (p : LieLatticePoints π K A.pinned.weights) (t : adjointLifts Γ S),
          pin p = t.val ∧
          (∀ q : Q D, coords π K A.pinned.weights p (ofAdd q.val) ∈
            (Units.map ((algebraMap E K).comp O.Integers.subtype).toMonoidHom).range) ∧
          singularPairing F K I hI κ (mapContinuousH1 e.toMonoidHom he
            (invariant S x h (liftTransporter hc t))) ≠ 1

end Langlands.Stabilization.Singular
