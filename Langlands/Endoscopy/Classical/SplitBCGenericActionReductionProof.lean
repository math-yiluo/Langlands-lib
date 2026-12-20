import Langlands.Endoscopy.Classical.SplitBCGenericActionReductionStatement
import Langlands.Endoscopy.Classical.SplitBCOpenCellProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # The generic-action comparison for p-adic `Sp_{2n}` and `SO_{2n+1}`: reduction

The general comparison `Tempered.ClassicalGenericActionStatement` implies its specialization
`SplitBC.GenericActionStatement`: the open-cell hypotheses come from the theorems
`SplitBC.closedStatement`, `SplitBC.openCellStatement` and `SplitBC.whittakerKernelStatement`
of `Langlands.Endoscopy.Classical.SplitBCOpenCellProof`, and smoothness of the inflated
translated representation comes from admissibility, continuity of the Levi conjugation and
continuity of the Levi projection (`SplitBC.projectionStatement`).
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker Tempered
open Langlands.Endoscopy.Classification
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u v w i g r o a j t m y l e d h b x s k

set_option maxHeartbeats 1600000 in
theorem genericActionReduction :
    GenericActionReductionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} := by
  intro hC W _ _ K B D G₀ M allowed hE2 hE1 F _ E _ _ _ _ _ σ hσ p _ Fp fam rank cut ψW w _ _ _ _
    ν _ ι _ _ rr n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin J _ _ _ X _ _ π hπ
    A V _ _ ρ e hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hres hcyc hid
  have hsm : ∀ a, IsSmooth ((w.act (π a)).comp
      (standardParabolic (b := fam) Fp cut).split.projection) := fun a =>
    isSmooth_comp _ (projectionStatement Fp fam rank cut)
      (isSmooth_comp _ w.levi.symm.continuous (hπ a).1)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC B D G₀ M allowed hE2 hE1 σ hσ
    (standardParabolic (b := fam) Fp cut) w ν rr n len sign pos hpos μ α θ hμ hθ hfin π hπ A ρ e
    hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hres hcyc hid
  refine ⟨h1, h2, h3, h4, h5, fun R Δ hgen => h6 _ _ (jacquetCell (b := fam) Fp cut) R Δ
    (closedStatement Fp fam rank cut).1 (closedStatement Fp fam rank cut).2
    (openCellStatement Fp fam rank cut) (whittakerKernelStatement Fp fam rank cut ψW)
    fun a ha => ?_⟩
  obtain ⟨hd, hdw, rest⟩ := hgen a ha
  exact ⟨hd, hdw, hsm a, rest⟩

end Langlands.Endoscopy.SplitBC
