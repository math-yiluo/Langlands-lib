import Langlands.Endoscopy.Tempered.CompactMeasuresStatement
import Langlands.Endoscopy.LieKernel.OrdinaryPairings
import Langlands.Endoscopy.LieKernel.Existence

/-! # Compatible ordinary kernels with compact volume one -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- Given ordinary pairing transport and kernel existence, fix the kernel of the
source before choosing the endoscopic data. Extend any such normalized kernel
to a compatible triple, preserving the specified ambient Haar measures. -/
def CompactKernelsStatement : Prop :=
  OrdinaryPairingsStatement.{0} → KernelExistenceStatement.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F),
    (IsConnectedReductive G → ∀ (B : Pairing G) (dg : Ambient G),
      ∃! P : Kernel G ψ, P.pairing = B ∧ P.dg = dg ∧
        CompactNormalized P.measures ∧ P.IsKernel) ∧
    ∀ (P : Kernel G ψ), CompactNormalized P.measures → P.IsKernel →
    ∀ {K : Type} [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
      (S H : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
      IsConnectedReductive S → IsConnectedReductive H →
      ∀ C : OrdinaryContext K G S H, C.CarriesRoots →
      ∀ (ds : Ambient S) (dh : Ambient H),
        ∃ (R : Kernel S ψ) (Q : Kernel H ψ),
          R.dg = ds ∧ Q.dg = dh ∧ CompactNormalized R.measures ∧
          CompactNormalized Q.measures ∧ C.Compatible P R Q

end Langlands.Endoscopy.Tempered
