import Langlands.Covering.KazhdanPatterson.KPArchSquareLimitStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularGraphProof
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityProof
import Langlands.Covering.KazhdanPatterson.KPArchMatchedCharacterProof
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof

/-! # Character limits of the regularized archimedean squares -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.TraceFormula.ArchimedeanUnitary
open KTheory NumberField _root_.MeasureTheory Filter
open scoped Classical _root_.Topology Manifold ContDiff
attribute [local instance] trivialCoefficientAction
attribute [local irreducible] IsTraceClass operatorTrace

/-- Cut off the squares before taking traces and use the same phase at every cutoff. -/
theorem kpArchSquareLimit : KPArchSquareLimitStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  intro Γ p j U E _ _ _ _ _ _ _ _ _ _ μ _ T B matchPair
  obtain ⟨hp, -, -, hcomp, -⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : Finite (ConnectedComponents Γ) := hcomp
  have hc := kpArchCharacterDensity K 2 p hp
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc.1
  have hj : j.range ≤ Subgroup.center Γ := by
    rintro _ ⟨a, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_center_iff.mp (C.datum.cocycle.inl_mem_center a) x.val)
  obtain ⟨M, hM, -, happrox⟩ := kpArchRegularGraph K n hζ C E
  have h (s : T) := happrox (B s) (kpArchTestSquare_spec μ j C.ε.val s).2.1
  choose d u hd using h
  refine ⟨d, u, fun s m => ⟨(hM _ _).mp ((hd s).1 m).1, ((hd s).1 m).2.2⟩, ?_⟩
  intro π q
  obtain ⟨Θ, hΘ, hq⟩ := hc.2.2 μ E π
  have hlim (s : T) : Tendsto (fun m => q (d s m)) atTop (𝓝 (q (B s))) := by
    have heq (b : T) : q b = ∫ x, b.val x * Θ x ∂μ := (hq b).2
    simp only [heq]
    exact (hd s).2 μ Θ hΘ
  refine ⟨hlim, ?_⟩
  intro _ _ ν _ X _ _ _ σ hσ t hnorm hne
  obtain ⟨b, f, hb, hf⟩ := hne
  obtain ⟨hg, ⟨z, hz, hphase⟩, hfactor⟩ := kpArchMatchedCharacter (E := E) μ j C.ε.val hj π
    ν σ hσ M (fun y hy => ((hM y.1 y.2).mp hy).1)
    (fun y hy => hnorm y.1 y.2 ((hM y.1 y.2).mp hy)) ⟨(b, f), (hM b f).mpr hb, hf⟩
  refine ⟨hg, hfactor, z, hz, fun w g hw => hphase (w, g) ((hM w g).mpr hw), ?_⟩
  intro s
  exact ((hlim s).const_mul z).congr' (Eventually.of_forall fun m =>
    (hphase (d s m, u s m) ((hd s).1 m).1).symm)

end Langlands.KazhdanPatterson
