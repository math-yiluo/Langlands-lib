import Langlands.Endoscopy.Classical.EvenOrthogonalGenericActionReductionStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # The generic-action comparison for p-adic quasi-split `SO_{2m+2}`: reduction

The general comparison `Tempered.ClassicalGenericActionStatement` implies its specialization
`EvenOrthogonal.MatrixModel.GenericActionStatement`: the open-cell hypotheses come from
`EvenOrthogonal.MatrixModel.openCellHypothesesStatement`, and smoothness of the inflated
translated representation comes from admissibility, continuity of the Levi conjugation and
continuity of the Levi projection.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker Tempered
open Langlands.Endoscopy.Classification
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w i g r o a j t m y l e d h b x s k

set_option maxHeartbeats 1600000 in
theorem genericActionReduction :
    GenericActionReductionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} := by
  intro hC W _ _ K B D G₀ M allowed hE2 hE1 F _ E _ _ _ _ _ σ hσ p _ Fp rank disc flag ψW w _ _ _ _
    ν _ ι _ _ rr n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin J _ _ _ X _ _ π hπ
    A V _ _ ρ e hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hres hcyc hid
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC B D G₀ M allowed hE2 hE1 σ hσ
    (standardParabolic Fp flag) w ν rr n len sign pos hpos μ α θ hμ hθ hfin π hπ A ρ e
    hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hres hcyc hid
  refine ⟨h1, h2, h3, h4, h5, fun R Δ hgen => h6 _ _ (jacquetCell Fp flag) R Δ
    (closedStatement Fp rank disc flag).1 (closedStatement Fp rank disc flag).2
    (openCellStatement Fp rank disc flag) (whittakerKernelStatement Fp rank disc flag ψW)
    fun a ha => ?_⟩
  obtain ⟨hd, hdw, rest⟩ := hgen a ha
  exact ⟨hd, hdw, isSmooth_comp _ (projectionStatement Fp rank disc flag)
    (isSmooth_comp _ w.levi.symm.continuous (hπ a).1), rest⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
