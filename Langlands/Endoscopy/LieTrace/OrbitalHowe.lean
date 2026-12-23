import Langlands.Endoscopy.LieTrace.ColumnSpan
import Langlands.Endoscopy.LieTrace.ColumnTransfer
import Langlands.Endoscopy.LieKernel.Analysis

/-! Howe finiteness for regular Lie orbital integrals. -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The case `M = G` of Howe finiteness with the orbital measure supplied at each point. -/
def OrbitalHoweStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ),
    IsConnectedReductive G → P.Converges → ∀ C : Set (Space G), BoundedOrbits G C →
      ∀ D : C → Module.Dual ℂ (SchwartzBruhat (Space G)),
        (∀ x f, D x f = P.J x.val f) → HoweFinite D

end Langlands.Endoscopy.LieTrace
