import Langlands.Endoscopy.LieTrace.ColumnTransfer
import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Nonvanishing local tests for Cartan integrals -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u i o

/-- Reindexing of the Cartan integral with constant coefficient suffices for a
nonzero integrated row on a test inside any regular neighbourhood. -/
def WeylPatchesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ)
    (E : Cartans H) {I : Type i} (B : OrbitalRows H I)
    {Ω : Type o} [MeasurableSpace Ω] (m : Measure Ω) (p : Ω → I),
    Q.IsKernel →
    (∀ (c : ℂ) (f : SchwartzBruhat (Space H)) t, Q.WeylSum E (fun z => Q.J z f * c) t →
      t = ∫ w, c * B.values Q f (p w) ∂m) →
    ∀ z, Regular H z → ∀ U ∈ 𝓝 z, ∃ f ∈ SchwartzBruhat.supportedIn U,
      (∫ w, B.values Q f (p w) ∂m) ≠ 0

end Langlands.Endoscopy.Generic
