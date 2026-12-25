import Langlands.Endoscopy.CoTempered.MixedBranch

/-! # Combining the two endpoint identifications with the same-type comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h₀ s₀ y₁ z₁ f j₁ z₂ uc ul

set_option maxHeartbeats 3000000 in
theorem mixedBranch : MixedBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,s₀,y₁,z₁,f,j₁,z₂,uc,ul} := by
  intro marked ambient products standard insertion split hatted block operators V grp top K B J Λ S R
    W dec ok c C dual hρ hg x y z p N q H h L A d I T sel M X E U j mark hc self facts group
    factors residual line kept b basis eq shape first second D G
  have labels : c.mark.ρ = M.b → c.X.block = C.ρ := by
    intro same
    apply c.blocks.basis.injective
    have src := congrArg (fun δ => matrixConstituents (c.mark.ordinary.weil δ)) (same.trans eq)
    simpa using (c.mark.ordinary.marked.trans c.blocks.gl).symm.trans (src.trans basis.line.source)
  have wd : wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ) =
      (basis.ρ C.ρ).val.comp (MonoidHom.inl _ SL₂) := by
    ext w : 1
    let a := (artinNorm c.X.D.factors.F c.X.D.factors.E).diagonal w
    change (basis.ρ C.ρ).val (w,a) = (basis.ρ C.ρ).val (w,1)
    have prod : (w,a) = (w,(1 : SL₂)) * (1,a) := by simp
    rw [prod, map_mul, basis.second, mul_one]
  have compare := split hatted block operators c C X E ⟨sel.occ,j⟩ A hc D.parity D.oldParity
    D.glParity basis.ρ basis.second (wd ▸ basis.line.target) shape facts group D.σ D.hσ
    D.continuous D.split D.ψW D.invariant D.cor D.full T G.inverse D.zero D.singleton D.whole D.plus
  obtain ⟨Y,⟨diag⟩,s,⟨norm⟩,paired,move,inverse⟩ := compare
  have erase : A.U.erase s = e (h.places (.inr (G.good,false))) := by
    have es : T.move.symm (p.component p.flipAll) = s := by rw [← move, AddEquiv.symm_apply_apply]
    exact es ▸ G.erase
  have end₀ : A.J.residual ((B.packet p.residual).label sel.occ) = I.F.quotient sel.j :=
    I.P.dual.injective ((G.inverse₀ _).trans sel.label)
  let tgt : TableIrr B := ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have end₁ : I.run.U.symm tgt = ⟨(B.P x).group,(B.packet x).label (N.matchOcc ⟨sel.occ,j⟩)⟩ := by
    dsimp only [tgt]
    rw [G.read, inverse]
  have endpoints := products standard insertion hc sel M mark factors residual line kept labels
    first G.amb tgt end₁ second
  have laws := ambient G.amb
  refine marked c C X E ⟨sel.occ,j⟩ A hc self ⟨Y,diag,T,s,norm,paired,move,inverse,I.T,I.swap,
    G.amb,laws,G.inputs laws,I.E,G.ext,G.one,G.good,G.keep,G.added,erase,G.diff,I.L,G.cover₀,G.cover,
    I.base,G.enlarged,?_,?_,endpoints.2,G.top⟩
  · rw [end₀]
    exact I.F.positive _
  · rw [end₀]
    exact endpoints.1

end Langlands.Endoscopy.CoTempered
