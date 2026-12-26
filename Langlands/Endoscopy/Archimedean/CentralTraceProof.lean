import Langlands.Endoscopy.Archimedean.CentralTrace
import Langlands.Endoscopy.Archimedean.CentralTestsProof
import Langlands.Endoscopy.Archimedean.TraceOccurrenceProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof

/-! # Weil integration of twisted matrix coefficients -/

noncomputable section
open Langlands.RealReductive Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Function

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe p u v w

namespace Central

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {π : OmegaRepresentation.{u,v,w} B ω}
  {δ : X} {dg : Measure G} {f F : X → ℂ}

private theorem fullTrace (z : ℂ) :
    π.HasTrace δ dg f z ↔ ∃ T : π.ordinary.Space →L[ℂ] π.ordinary.Space,
      IsTraceClass T ∧ operatorTrace T = z ∧ ∀ x : π.ordinary.Space,
        Integrable (fun g => f (B.left g δ) • π.ordinary.action g (π.op δ x)) dg ∧
        T x = ∫ g, f (B.left g δ) • π.ordinary.action g (π.op δ x) ∂dg := by
  let ι : (⊤ : Subgroup G) → G := Subtype.val
  have hs : MeasurableSet ((⊤ : Subgroup G) : Set G) := MeasurableSet.univ
  have hi : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hs
  have hm : (dg.comap ι).map ι = dg := by
    have hr : range ι = univ := eq_univ_of_forall (fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
    rw [hi.map_comap, hr, restrict_univ]
  have h₁ (x : π.ordinary.Space) := hi.integrable_map_iff (μ := dg.comap ι)
    (g := fun g => f (B.left g δ) • π.ordinary.action g (π.op δ x))
  have h₂ (x : π.ordinary.Space) := hi.integral_map (μ := dg.comap ι)
    (fun g => f (B.left g δ) • π.ordinary.action g (π.op δ x))
  simp only [hm] at h₁ h₂
  simp only [OmegaRepresentation.HasTrace, HasTwistedTraceOn, h₁, h₂, comp_def, ι]

variable [IsTopologicalGroup G] [dg.IsHaarMeasure]
  {C : Subgroup G} [MeasurableSpace C] [BorelSpace C]
  [MeasurableSpace (LeftQuotient C)]
  {dc : Measure C} [dc.IsMulRightInvariant] {χ : C →* ℂ}
  {ν : Measure (LeftQuotient C)}

/-- Matrix coefficients of the averaged test are the orbital averages of
those for the original test. Their integrals characterize the operator. -/
theorem compare (hν : IsCompatible C dg dc ν) (hπ : π.CentralAction C χ)
    (hf : Continuous (fun g => f (B.left g δ)))
    (hs : HasCompactSupport (fun g => f (B.left g δ)))
    (hF : ∀ t, F t = ∫ c : C, χ c * f (B.left c.val t) ∂dc) (z : ℂ) :
    π.HasTrace δ dg f z ↔ π.HasCentralTrace δ C ν F z := by
  let v (x : π.ordinary.Space) (g : G) := π.ordinary.action g (π.op δ x)
  let a (x y : π.ordinary.Space) (g : G) := f (B.left g δ) * inner ℂ y (v x g)
  have hv (x) : Continuous (v x) :=
    π.ordinary.continuous_action.comp (continuous_id.prodMk continuous_const)
  have ha (x y) : Continuous (a x y) := hf.mul (continuous_const.inner (hv x))
  have hc (x y) : HasCompactSupport (a x y) := hs.mul_right
  have hi (x) : Integrable (fun g => f (B.left g δ) • v x g) dg :=
    (hf.smul (hv x)).integrable_of_hasCompactSupport hs.smul_right
  have hq (x y) (g : G) : quotientAverage C dc (a x y) (Quotient.mk _ g) =
      F (B.left g δ) * inner ℂ y (v x g) := by
    rw [quotientAverage_mk, hF, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with c
    simp only [a, v, B.mul_left, map_mul, mul_apply_eq_comp, hπ c, inner_smul_right]
    ring
  have hw (x y) : (∫ q, quotientAverage C dc (a x y) q ∂ν) =
      inner ℂ y (∫ g, f (B.left g δ) • v x g ∂dg) := by
    rw [hν.integral_formula _ (ha x y) (hc x y), ← integral_inner (hi x)]
    simp only [inner_smul_right, a]
  rw [fullTrace]
  constructor
  · rintro ⟨T, hT, hz, ht⟩
    refine ⟨T, hT, hz, fun x y => ⟨quotientAverage C dc (a x y), hq x y,
      hν.averaging_integrable _ (ha x y) (hc x y), ?_⟩⟩
    rw [(ht x).2]
    exact (hw x y).symm
  · rintro ⟨T, hT, hz, ht⟩
    refine ⟨T, hT, hz, fun x => ⟨hi x, ext_inner_left ℂ fun y => ?_⟩⟩
    obtain ⟨b, hb, _, he⟩ := ht x y
    have eq : b = quotientAverage C dc (a x y) := by
      funext q
      induction q using Quotient.inductionOn with
      | h g => exact (hb g).trans (hq x y g).symm
    rw [he, eq]
    exact hw x y

end Central

theorem centralTrace : CentralTraceStatement.{p,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ _ R X _ B hB δ C _ _ _ _ dg _ dc _ _ χ hc hC hχ A D
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let := R.secondCountableTopology
  let : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace C := hC.sigmaCompactSpace
  let := R.isMulRightInvariant_of_isHaarMeasure dg
  refine ⟨compatibleMeasureExists C hC dg dc, ?_⟩
  intro ν hν ω π hπ
  have cmp (f : A.test) (F : D.test) (hF : ∀ t, F.val t = ∫ c : C,
      χ c * f.val (B.left c.val t) ∂dc) (z : ℂ) :
      π.HasTrace δ dg f.val z ↔ π.HasCentralTrace δ C ν F.val z :=
    Central.compare hν hπ (f.property δ).1.continuous (f.property δ).2 hF z
  refine ⟨cmp, ?_⟩
  intro Ω F z hΩ ht hz
  obtain ⟨P, hP, _, lift⟩ := centralTests R B hB δ C dc χ hc hC hχ
  obtain ⟨f, hf, htypes⟩ := lift F
  have hF := hP f
  rw [hf] at hF
  have hleft : dg.IsMulLeftInvariant := inferInstance
  let m : MeasurableSpace A.G := ‹MeasurableSpace G›
  let b : BorelSpace A.G := ‹BorelSpace G›
  let μ : Measure A.G := dg
  have hl : μ.IsMulLeftInvariant := hleft
  exact @trace_detects A ω m b δ μ hl π Ω f z
    ((htypes Ω).1.mpr hΩ) ((cmp f F hF z).mpr ht) hz

end Langlands.Endoscopy.Archimedean.CompactTransfer
