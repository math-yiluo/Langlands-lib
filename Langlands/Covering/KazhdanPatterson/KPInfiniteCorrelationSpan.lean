import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothingTransport
import Langlands.Covering.KazhdanPatterson.KPArchCorrelationSpanProof
import Langlands.TraceFormula.ArchimedeanCharacterKernels

/-! # Spanning the infinite adelic kernels by correlations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open MeasureTheory Set
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis
open Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "M" => Langlands.Global.ArchimedeanMatrix K (r+1)
local notation "A" => Langlands.Global.ArchimedeanGL K (r+1)
local notation "e" => archimedeanGLCoordinates K (r+1)
local notation "Test" => SmoothCompactKernel K (r+1)
local notation "Model" => ManifoldTestFunction 𝓘(ℝ, M) A
local notation "m" => leftHaarMeasure K (r+1)

private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
private local instance : CompleteSpace M := inferInstanceAs (CompleteSpace
  (Fin (r+1) → Fin (r+1) → NumberField.mixedEmbedding.mixedSpace K))
private local instance : LocallyCompactSpace A :=
  letI : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace
    (Fin (r+1) → Fin (r+1) → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).locallyCompactSpace
private local instance : SecondCountableTopology A :=
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology
    (Fin (r+1) → Fin (r+1) → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).isEmbedding.secondCountableTopology

/-- Pull a compact smooth test back along the archimedean coordinate isomorphism. -/
def kpKernelFromModel : Model →ₗ[ℂ] Test where
  toFun f := ⟨⟨f.val ∘ e, by
    change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun g : A => f.val (e ((e).symm g)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using f.contMDiff⟩,
    f.hasCompactSupport.comp_homeomorph (e).toHomeomorph⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complex linear span of correlations in the full infinite adelic test space. -/
theorem kpInfiniteCorrelationSpan (f : Test) : f ∈ Submodule.span ℂ (Set.range (correlation m)) := by
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  let ν := (m).map e
  have : (m).IsInvInvariant := kpTraceLinearHaar_inv
  have : ν.IsInvInvariant := isInvInvariant_map_continuousMulEquiv e m
  have : ν.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map m e
  let F : Model := ⟨f.val.val ∘ (e).symm, f.val.property, f.property.comp_homeomorph (e).symm.toHomeomorph⟩
  have he : kpKernelFromModel F = f := by
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    exact congrArg f.val.val ((e).symm_apply_apply g)
  have hk : ((MonoidHom.id A).ker : Set A).Finite :=
    (Set.finite_singleton (1 : A)).subset fun _ hx => MonoidHom.mem_ker.mp hx
  have hs := kpArchCorrelationSpan (E := M) (MonoidHom.id A) (Homeomorph.refl A).isLocalHomeomorph
    Function.surjective_id hk ν F
  rw [← he]
  clear he
  clear_value F
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s,rfl⟩ := h
    refine Submodule.subset_span ⟨kpKernelFromModel s, ?_⟩
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    change (correlation m (kpKernelFromModel s)).val.val g = (kpManifoldCorrelation ν s).val (e g)
    rw [correlation_apply, kpManifoldCorrelation_apply]
    let j := (e).toHomeomorph.toMeasurableEquiv
    change _ = ∫ x, star (s.val x) * s.val (x * e g) ∂Measure.map j m
    rw [integral_map_equiv]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change star (s.val (e x)) * s.val (e (x * g)) = star (s.val (e x)) * s.val (e x * e g)
      rw [map_mul])
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

end Langlands.KazhdanPatterson
