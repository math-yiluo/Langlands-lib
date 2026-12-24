import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Compatible kernels for ordinary endoscopic data -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- When the pinned map matches roots and coroots, choose the three kernels with
prescribed group Haar measures and self-dual Cartan measures in the torus exponential charts. -/
def OrdinaryExistenceStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ C : OrdinaryContext K G S H, C.CarriesRoots →
    ∀ (dg : Ambient G) (ds : Ambient S) (dh : Ambient H)
      (ψ : UnitaryAdditiveCharacter F),
      ∃ (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
        P.dg = dg ∧ R.dg = ds ∧ Q.dg = dh ∧ C.Compatible P R Q ∧
        (∀ x (hx : Regular G x), CartanExponential G x (P.dZ x) (P.measures x hx).dh) ∧
        (∀ z (hz : Regular S z), CartanExponential S z (R.dZ z) (R.measures z hz).dh) ∧
        (∀ y (hy : Regular H y), CartanExponential H y (Q.dZ y) (Q.measures y hy).dh)

end Langlands.Endoscopy.LieKernel
