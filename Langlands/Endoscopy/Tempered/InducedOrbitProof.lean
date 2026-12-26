import Langlands.Endoscopy.Tempered.InducedOrbitStatement
import Langlands.Endoscopy.Tempered.InducedGermProof
import Langlands.Endoscopy.Generic.QuotientOrbitsProof

/-! # Isolation and multiplicity on the split source -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction MulAction Set
open Langlands.Endoscopy.Generic

universe g i j x v o k r

theorem inducedOrbit : InducedOrbitStatement.{g,i,j,x,v,o,k,r} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ μ _ L _ _ P q δ U χ N ξ
    cells J _ ρ W hs hm R D O _ A _ m f a hf hlat
  let := t2Space_of_finiteDimensional F A.Y
  obtain ⟨hc, -, z, hcone, hopen, hdist, hsep, hq, hl⟩ := hf
  let C := f ⁻¹' {f 0}
  have hclosed : IsClosed C := isClosed_singleton.preimage hc
  have hr (b) : orbit G (A.x b) ⊆ C := by
    rw [show C = _ from hcone]
    exact (subset_iUnion (fun b => orbit G (A.x b)) b).trans subset_union_left
  have hk (j) : orbit G (z j) ⊆ C := by
    rw [show C = _ from hcone]
    exact (subset_iUnion (fun j => orbit G (z j)) j).trans subset_union_right
  obtain ⟨ho, hi, -, -, ha⟩ :=
    quotientOrbits A z C hclosed hr hk hopen hdist hsep hq hl
  refine ⟨ho, hi, (ha a).1, (ha a).2, hlat, ?_⟩
  rintro ⟨b, i⟩
  apply (D b).functional_line U χ _ i
  intro hb
  obtain ⟨hP, hU, hC, hlim, hker, hgeom⟩ := cells
  obtain ⟨e⟩ := Whittaker.bruhatHeredity P U q δ χ N ξ (ρ.rep b.val)
    hP hU hC hlim hker hgeom (hs b.val)
  exact e.finrank_eq.symm.trans (hm b.val (e.toEquiv.nontrivial_congr.mpr hb))

end Langlands.Endoscopy.Tempered
