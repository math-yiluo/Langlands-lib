import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Change of Fourier data in ordinary Lie algebra endoscopy -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Invariance with fixed relative normalization, together with the change of
transfer factor on replacing the two bicharacters. -/
def OrdinaryChangeStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ (C : OrdinaryContext K G S H) (D : OrdinaryData G H), OrdinaryGeometry C D →
    ∀ (ψ ψ' : UnitaryAdditiveCharacter F)
      (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ)
      (P' : Kernel G ψ') (R' : Kernel S ψ') (Q' : Kernel H ψ'),
      C.Compatible P R Q → C.Compatible P' R' Q' →
      (OrdinaryComparison K D P Q ↔ OrdinaryComparison K D P' Q') ∧
      ∀ (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H),
        (∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w))) →
        (∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w))) →
        ∀ y x, D.image y x →
          D.Δ (σ y) (τ x) = (P'.gamma * Q.gamma / (P.gamma * Q'.gamma)) * D.Δ y x

end Langlands.Endoscopy.LieKernel
