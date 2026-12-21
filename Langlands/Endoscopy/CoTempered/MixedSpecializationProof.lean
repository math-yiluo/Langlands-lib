import Langlands.Endoscopy.CoTempered.MixedSpecialization
import Langlands.Endoscopy.CoTempered.DiagramRegularityProof
import Langlands.Endoscopy.CoTempered.DiagramSpecializationProof
import Langlands.Endoscopy.CoTempered.RawContinuationProof
import Langlands.Endoscopy.CoTempered.TraceGammaProof
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Specialization with generic products and separate integral realizations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Mixed

universe u g r m n
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

/-- The chart from `t` to `s` sends `V`-fixed vectors to vectors fixed
by the intersection of `V` with the compact open subgroup. -/
theorem Series.admissible {S : Type*} (A : Series.{g,r} S K) (s t : S)
    (h : IsAdmissible (A.induced s).act) : IsAdmissible (A.induced t).act := by
  refine ⟨Induction.smoothInduced_smooth _ _, fun V => ?_⟩
  let E := fixedVectors (A.induced t).act V.toSubgroup
  let F := fixedVectors (A.induced s).act (K ⊓ V).toSubgroup
  let _ : Module.Finite ℂ F := h.2 (K ⊓ V)
  have hf (x : E) : A.chart t s x.val ∈ F := by
    intro v
    let k : K := ⟨v.val, v.property.1⟩
    have hx : (A.induced t).act k.val x.val = x.val := x.property ⟨v.val, v.property.2⟩
    change (A.induced s).act k.val (A.chart t s x.val) = A.chart t s x.val
    rw [← A.chart_act, hx]
  let T : E →ₗ[ℂ] F := ((A.chart t s).toLinearMap.comp E.subtype).codRestrict F hf
  apply Module.Finite.of_injective T
  exact fun x y hxy => Subtype.ext ((A.chart t s).injective (congrArg Subtype.val hxy))

set_option maxHeartbeats 1100000 in
theorem Mixed.UpperSeries.Images.admissible {b : ℕ+} {k : ℕ} {e : Fin k → ℝ}
    {Y : UpperSeries.{g,r} b k K} (J : Y.Images e) :
    (J.diagram.compact.fiber 0).AdmissibleSteps := by
  let p := exponents b e 0
  exact ⟨Y.P₁.admissible 0 p Y.admOne,
    isAdmissible_of_injective (J.left.inclusion 0) (J.left.injective 0)
      (Y.P₀.admissible 0 p Y.admZero),
    (Y.P₂.translate Y.w₂).admissible 0 p Y.admTwo',
    Y.wP₁.admissible 0 p Y.admOne'⟩

set_option maxHeartbeats 3000000 in
/-- The same two image factorizations supply the compact charts, the
punctured comparison and the regularity of the vertical maps. -/
theorem mixedSpecialization : MixedSpecializationStatement.{u,g,r,m,n} := by
  intro law G _ _ _ _ _ _ K b k e Y H J g₀ hg hn hi P L N O R _ _ _ _ _ _ μN _
    X μ l T I dual hw hM hc hm hreg hinj a d U ho hu htest D F ι hι hnv
  have hupper := H.upper_of_four J law hg hn hi
  have hregular := diagramRegularity D.charts D.intermediate J.admissible (H.regular J hreg)
  obtain ⟨w₀, hw₀, ⟨V⟩⟩ := H.integralLine J R μN X μ T I hM hc hm ho hu htest
  have hraw := @rawContinuation G _ _ _ _ _ _ P L N O R V.closed
    V.meas V.borel V.measM V.borelM V.measR V.borelR V.μ V.haar V.ν V.ν₀
    V.lift V.same V.maximal V.refined D.fiber D.charts V.raw J.bottom a d
    V.chamber V.regular V.scales
  obtain ⟨hf, hratio, _⟩ := traceGamma X μ T R (J.I.modelLift J.w) w₀ I hw hw₀ dual
  obtain ⟨f, hf₀⟩ := hnv
  rw [← hratio]
  exact specialization D.fiber D.charts J.bottom a d _ _ _ ι hupper hraw hf hregular hinj
    ⟨ι.top f, hf₀⟩ ⟨f, hf₀⟩ hι

end Langlands.Endoscopy.CoTempered.MainDiagram
