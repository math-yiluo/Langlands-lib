import Langlands.Endoscopy.CoTempered.MixedMarkedSplit

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l uc ul

theorem mixedMarkedSplit :
    MixedMarkedSplitStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} := by
  intro hHat hShape hGL V _ _ K B J Λ S R W _ ok c C D' E x y z p N j q H h L dual hg hρ A
    hC ε hpar hgl m ρ hρ1 hρ2 hA hfacts hG σ hσ hc hσl ψW hψW cor hcF T hT hneg hminus
    whole plus
  obtain ⟨-, -, -, hlast⟩ :=
    hHat c.X C hC c.blocks ε hpar hgl ρ hρ1 hρ2 E.A hA
  obtain ⟨Y, zl, hdiag, hlabels, hpos, hblocks⟩ := hlast dual hρ hg
  have hY : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y :=
    ⟨hdiag, hpos, zl, hlabels, hblocks⟩
  have hshapeA : MixedOperators.Shape E.A :=
    (hShape (ρ C.ρ) (c.blocks.basis C.ρ) (hρ1 C.ρ) hρ2 (C.d - 1).toPNat' E.A hA).some
  have hshape : MixedOperators.Shape (Y.X Y.k.castSucc) := by
    have h1 := Y.mixedDim
    have h2 := Y.mixed
    revert h2
    generalize Y.X Y.k.castSucc = X0
    revert X0
    rw [h1]
    intro X0 h2
    exact (eq_of_heq h2) ▸ hshapeA
  refine ⟨Y, hdiag, T.move.symm (p.component p.flipAll), ?_, (hfacts y (le_of_eq
    (congrArg _ hG))).1, AddEquiv.apply_symm_apply _ _, hT _⟩
  refine MixedSplitInput.normalizations hGL c.X.D.factors.lift c.X.D.factors.ψE c.X.D.factors.μ
    c.X.D.factors.selfDual Y hshape hpos σ hσ hc hσl ψW hψW cor hcF T _ (whole Y hY)
    (plus Y hY) hneg ?_
  rw [hminus]
  have h1 := Y.glDim
  have h2 := Y.gl
  revert h2
  generalize Y.X (Fin.last Y.m) = X0
  revert X0
  rw [h1]
  intro X0 h2
  rw [eq_of_heq h2]

end Langlands.Endoscopy.CoTempered
