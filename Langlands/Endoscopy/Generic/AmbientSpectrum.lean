import Langlands.Endoscopy.Generic.OrdinaryClasses
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Ambient root values on the endoscopic Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The set of values of the ambient roots on a pinned representative is
stable and constant on reverse fibres. Zero detects the complement of the
row locus on elements admitting such a representative. -/
def AmbientSpectrumStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), C.CarriesRoots →
    ∃ (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus) (σ : Space H → Set K),
      (∀ ν : cocharacterLattice C.pinH.toSplitPinning.torus, ν ≫ a.hom = C.ell ν) ∧
      (∀ y v, OnPin C.pinH y v →
        σ y = Set.range (fun i => (Lie.characterValue (a.hom ≫
          C.pinS.toSplitPinning.rootDatum.root i) v.val : DualNumber K).snd) ∧
        (y ∈ C.Rows ↔ 0 ∉ σ y)) ∧
      (∀ y y', y' ∈ LieKernel.stable H K y → σ y = σ y') ∧
      (∀ y y' x, C.Diagram y x → C.Diagram y' x → σ y = σ y')

end Langlands.Endoscopy.Generic
