import Langlands.Stabilization.Singular.CentralTranslation
import Langlands.Endoscopy.Weighted.LieOrbitFactor

/-! # The adjoint character and cancellation for singular classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
  Endoscopy.StableOrbit Endoscopy.Weighted.LieOrbitFactor
set_option autoImplicit false
universe u v w

/-- Action of a rational adjoint element on the rational classes of a
stable orbit with connected reductive stabilizer. An invariant family of
signed orbital terms cancels when the translating character is nontrivial. -/
def SingularAdjointStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I)
    (a : Choice F I), IsEllipticChoice F K a →
    let Γ := K ≃ₐ[F] K
    ∀ (S : Type v) [Group S] [MulDistribMulAction Γ S] (V : Type w)
      [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
      (x : MulAction.fixedPoints Γ V) (hc : Subgroup.center S ≤ isotropy S x)
      (h : ∀ g : S, IsLocallyConstant (fun σ : Γ => σ • g))
      (e : isotropy S x ≃* I.affinePoints (CommAlgCat.of F K))
      (he : ∀ (σ : Γ) z, e (σ • z) = σ • e z),
      Finite (RationalClasses S x) ∧
      ∀ κ : fixedDual (fundamentalGroupGalois F I K hI),
      ∃ (W : RationalClasses S x → ℂˣ) (χ : adjointLifts Γ S →* ℂˣ),
        (∀ g : Transporter S x, W (rationalClass S x g) = singularPairing F K I hI κ
          (mapContinuousH1 e.toMonoidHom he (invariant S x h g))) ∧
        (∀ t, χ t = W (rationalClass S x (liftTransporter hc t))) ∧
        ∀ t : adjointLifts Γ S, ∃ p : Equiv.Perm (RationalClasses S x),
          (∀ g : Transporter S x, p (rationalClass S x g) = rationalClass S x (translate hc t g)) ∧
          (∀ c, W (p c) = χ t * W c) ∧
          ∀ B : RationalClasses S x → ℂ, (∀ c, B (p c) = B c) → χ t ≠ 1 →
            ∑ᶠ c, (W c : ℂ) * B c = 0

end Langlands.Stabilization.Singular
