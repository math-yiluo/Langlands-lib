import Langlands.Endoscopy.Weighted.GalleryMass
import Langlands.Endoscopy.Weighted.ParabolicMassProof
import Langlands.Endoscopy.Weighted.RankOneLimitProof

/-! # Positive mass for the product of corrected Iwasawa height ratios -/

open MeasureTheory Filter Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t e r

namespace HeightGallery

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- A common multiplier suffices to descend all adjacent ratios continuously. -/
private theorem exists_ratios (L : HeightGallery H) :
    ∃ R : Fin L.length → LeftQuotient H → ℝ, (∀ i, Continuous (R i)) ∧
      ∀ i g, R i (leftQuotientMap H g) = L.v i.succ g / L.v i.castSucc g := by
  let f (i : Fin L.length) (g : G) := L.v i.succ g / L.v i.castSucc g
  have hinv (i : Fin L.length) (h : H) (g : G) : f i (h.val * g) = f i g := by
    obtain ⟨c, hc, hm⟩ := L.equiv h
    unfold f
    rw [hm, hm, mul_div_mul_left _ _ hc.ne']
  refine ⟨fun i => descend H (f i) (hinv i), ?_, fun _ _ => rfl⟩
  intro i
  apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
  exact (L.cont i.succ).div (L.cont i.castSucc) (fun g => (L.pos _ g).ne')

omit [IsTopologicalGroup G] in
/-- Expanding the product of all heights at its two ends also works for length zero. -/
private theorem telescope (L : HeightGallery H) (g : G) :
    (∏ i : Fin L.length, L.v i.succ g / L.v i.castSucc g) =
      L.v (Fin.last L.length) g / L.v 0 g := by
  have h := (Fin.prod_univ_succ (fun i => L.v i g)).symm.trans
    (Fin.prod_univ_castSucc (fun i => L.v i g))
  rw [Finset.prod_div_distrib, div_eq_div_iff
    (Finset.prod_ne_zero_iff.mpr fun i _ => (L.pos i.castSucc g).ne') (L.pos 0 g).ne',
    mul_comm, h, mul_comm]

variable [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {T : Type t} {l : Filter T} {a : T → ℝ≥0}

/-- The numerator on the radical is the whole ratio in a chart adapted to its denominator. -/
private theorem ratio_on_chart (L : HeightGallery H) (U : ParabolicMotion B C A H l a)
    (i j : Fin (L.length + 1)) (hi : L.adapted U i)
    (q : LeftQuotient H → ℝ) (hq : ∀ g, q (leftQuotientMap H g) = L.v j g / L.v i g)
    (x : U.D.Source) : q (U.D.quotient x) = L.v j x.2.1.val := by
  obtain ⟨p, n, k⟩ := x
  induction p using Quotient.inductionOn with
  | h m =>
    obtain ⟨c, hc, hm⟩ := hi.2 m
    change q (leftQuotientMap H (U.D.P.i m * (n.val * k.val))) = L.v j n.val
    rw [hq, hm, hm, mul_div_mul_left _ _ hc.ne', hi.1, div_one]

end HeightGallery

/-- The product of the root corrections times the raw terminal norm has positive mass. -/
theorem galleryMass : GalleryMassStatement.{u,v,w,z,t,e,r} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C A H T l _ a U L V F _ _ _ _ _
    χ d hstep hν hp Z _ μ f hf K hK hpos hfin W hW hterm
  obtain ⟨R, hcont, hR⟩ := L.exists_ratios
  let r (i : Fin L.length) (b : T) (x : LeftQuotient H) :=
    ‖χ i b - (χ i b)⁻¹‖ ^ d i * R i x
  have hfactor (i : Fin L.length) : (V i).factor (r i) := by
    obtain ⟨had, hloc, ht, hne, h, k, s, hm, _, hpoly, heq⟩ := hstep i
    refine ⟨hloc, fun b => measurable_const.mul (hcont i).measurable, h, hm, ?_, ?_⟩
    · filter_upwards [heq] with b hb
      filter_upwards [hb] with x hx
      unfold r
      rw [hx, L.ratio_on_chart (V i) i.castSucc i.succ had (R i) (hR i) x]
    · let : SecondCountableTopology (LeftQuotient A) :=
        (leftQuotient_isOpenQuotientMap A).secondCountableTopology
      let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
      let : (V i).D.l.ν.Regular := (V i).D.l.compat.regular
      let : LocallyCompactSpace (V i).D.P.U := (V i).D.P.closed.locallyCompactSpace
      let : SecondCountableTopology (V i).D.P.U :=
        Topology.IsEmbedding.subtypeVal.secondCountableTopology
      exact Measure.ae_smul_measure
        (RankOne.ratioLimit F T l _ _ (V i).D.l.ν (V i).D.P.du (χ i) k s h ht hne hpoly) _
  refine (parabolicMass U).2 Z μ f hf K hK hpos hfin
    (fun b z => (∏ i, ‖χ i b - (χ i b)⁻¹‖ ^ d i) * W b z)
    (fun b => measurable_const.mul (hW b)) (Fin L.length) V r hfactor hν hp ?_
  obtain ⟨hzero, hterm⟩ := hterm
  have hprod (g : G) : (∏ i, R i (leftQuotientMap H g)) =
      L.v (Fin.last L.length) g / L.v 0 g := by
    simp only [hR, L.telescope]
  have href (x : U.D.Source) : (∏ i, R i (U.D.quotient x)) =
      L.v (Fin.last L.length) x.2.1.val :=
    L.ratio_on_chart U 0 (Fin.last L.length) hzero (fun q => ∏ i, R i q) hprod x
  filter_upwards [hterm] with b hb
  filter_upwards [hb] with x hx
  dsimp only [r] at hx ⊢
  intro hz
  rw [hx hz, Finset.prod_mul_distrib, href]

end Langlands.Endoscopy.Weighted.Unramified
