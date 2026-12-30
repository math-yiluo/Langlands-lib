import Langlands.Endoscopy.LieKernel.Existence
import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.LieTrace.OrdinaryTorusMeasure

/-! # Ordinary Lie kernels with prescribed compact subgroup masses -/

namespace Langlands.Endoscopy.Transfer.Exponential

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances NNReal

universe u

variable {F : Type u} [Field F]

/-- Positive masses for regular centralizers, constant on rationally conjugate tori. -/
structure TorusMass (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] where
  value : Space G → ℝ≥0
  pos : ∀ x, Regular G x → 0 < value x
  conj : ∀ x y, Regular G x → Regular G y → ∀ g, SendsTorus G x y g → value x = value y

variable {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- The same compact mass on the two sides of each inner or admissible identification. -/
def TorusMass.Compatible {K : Type u} [Field K] [Algebra F K]
    (C : OrdinaryContext K G S H) (rG : TorusMass G) (rS : TorusMass S) (rH : TorusMass H) :
    Prop :=
  (∀ {x z} (X : RegularChart x) (Z : RegularChart z) (a : X.T ≅ Z.T)
    (h : affinePoints C.sc.cover (CommAlgCat.of F K)),
    C.InnerAt X Z a h → rG.value x = rS.value z) ∧
  ∀ {y z}, C.ImageAt y z → rH.value y = rS.value z

/-- Each regular stabilizer's largest compact subgroup has the prescribed mass. -/
def TorusMass.RealizedBy [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F} (r : TorusMass G) (P : Kernel G ψ) : Prop :=
  ∀ x (hx : Regular G x), HasCompactMass (P.measures x hx).dh (r.value x)

/-- Construct compatible Lie kernels for the given group measures and compact masses. -/
def CompactKernelStatement : Prop :=
  KernelExistenceStatement.{u} →
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ C : OrdinaryContext K G S H, C.CarriesRoots →
    ∀ (dg : Ambient G) (ds : Ambient S) (dh : Ambient H) (ψ : UnitaryAdditiveCharacter F)
      (rG : TorusMass G) (rS : TorusMass S) (rH : TorusMass H),
      TorusMass.Compatible C rG rS rH →
      ∃ (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
        P.dg = dg ∧ R.dg = ds ∧ Q.dg = dh ∧ C.Compatible P R Q ∧
        rG.RealizedBy P ∧ rS.RealizedBy R ∧ rH.RealizedBy Q

end Langlands.Endoscopy.Transfer.Exponential
