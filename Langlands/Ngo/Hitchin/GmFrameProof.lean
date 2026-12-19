import Langlands.Ngo.Hitchin.GmFramePull
import Langlands.Ngo.Hitchin.GmFrameEssSurj
import Langlands.Ngo.Hitchin.GmFrameProduct

/-! # Frames of line bundles as multiplicative torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

namespace GmFrame

instance isEquivalence (Y : Scheme.{u}) : (frameFunctor Y).IsEquivalence where

/-- The frame torsor equivalence with its compatibilities. -/
def gmFrameEquivalence : GmFrameEquivalence.{u} where
  equiv Y := (frameFunctor Y).asEquivalence
  frame L T := frameEquiv L T
  restrict L _ _ i p := frameEquiv_comp L i p
  scalar L T g p := frameEquiv_smul L T g p
  map v T p := frameEquiv_map v T p
  pullIso f := pullIso f
  product {Y P Q} D := by
    let E := (frameFunctor Y).asEquivalence
    obtain ⟨e⟩ := nonempty_productHom D (E.counitIso.inv.app P) (E.counitIso.inv.app Q)
    simp only [torsorLineClass]
    rw [← LineBundle.classOf_tensor Langlands.Scheme.Modules.pullbackTensorComparisonIsIso]
    exact (LineBundle.classOf_eq_iff_iso _ _).mpr ⟨(E.inverse.map e ≫ E.unitIso.inv.app _).iso⟩

end GmFrame

theorem gmFrameStatement : GmFrameStatement.{u} := ⟨GmFrame.gmFrameEquivalence⟩

end Langlands.Ngo.Hitchin
