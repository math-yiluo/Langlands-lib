import Langlands.Stabilization.Local.Archimedean.RealLocalDefect

/-! # Signed extension and local cuspidal representatives of the real defect -/

noncomputable section
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
open RealKData

/-- MW IX.8.2 in torus coordinates, on the regular generators of the real K-space. -/
theorem realLocalDefect : RealLocalDefectStatement := by
  intro hcenter hbound hjump A C W _ _ D Z act
  -- Prove (3) on a single chart before choosing an atlas.
  have extend (p : D.K) (T : D.Torus Z p) (B : T.Arrangement) (ha : B.Inputs act) (f : C.Q) :
      B.Extends (T.difference f) 0 := by
    obtain ⟨heq, ⟨⟨m, U, hU⟩, hgrowth⟩, hoff, hjumps, hpatch⟩ := ha
    have hsmooth (g : C.Q) : ContDiffOn ℝ ∞ (T.difference g) T.domain :=
      (heq.2.1 g).sub (heq.1 g)
    have hcentral := (hcenter D act).1 p T heq
    have hder := hbound T.reg T.isOpen B.roots B.cut T.hc U hU
      (fun z g => act z g) T.difference hsmooth hcentral hgrowth
    refine hpatch _ (hsmooth f) (hoff f) (fun P => hder P f) ?_
    intro w hw
    obtain ⟨s, t, L, L', K, K', hs, ht, hd, hc, hI, hJ, dI, dJ, eL, eK⟩ := hjumps f w hw
    exact hjump w s t hs ht hd hc (T.ordinary f) (T.endoscopic f) L L' K K' hI hJ dI dJ eL eK
  refine ⟨extend, ?_⟩
  intro S atlas f p pt
  obtain ⟨H, hcover, hrec, hI, hJ, hdes, hell⟩ := atlas p pt
  let g := fun i => (H.T i).difference f
  -- Covariance (1) and nonelliptic vanishing (2) hold on the full regular charts.
  have cov : H.Covariant g := by
    intro i j X hx Y hy c h
    simp only [g, Torus.difference, Pi.sub_apply, hJ f i j X hx Y hy c h,
      hI f i j X hx Y hy c h, mul_sub]
  have zero : ∀ i ∉ H.elliptic, ∀ X ∈ (H.T i).domain, g i X = 0 := by
    intro i hi X hx
    obtain ⟨m, d, I, J, e, hord, hend⟩ := hdes i hi X hx
    simp only [g, Torus.difference, Pi.sub_apply, hend, hord, e, sub_self]
  obtain ⟨q, hq, hcusp, hlocal⟩ := hrec g cov zero (fun i hi => extend p _ _ (hell i hi) f)
  -- Shrink to the neighbourhoods on which this same q realizes the family.
  choose V hV hval using hlocal
  obtain ⟨U, hopen, hpt, hU⟩ := hcover V hV
  refine ⟨U, hopen, hpt, q, hq, hcusp, ?_⟩
  intro δ hδ hmeet d hd
  obtain ⟨i, X, hx, c, heval, hord, hend⟩ := hU δ hδ hmeet d hd
  rw [heval, hval i hx]
  simp only [g, Torus.difference, Pi.sub_apply, defect, LinearMap.sub_apply,
    LinearMap.sum_apply, hend, hord, mul_sub]

end Langlands.Stabilization.Local.Archimedean
