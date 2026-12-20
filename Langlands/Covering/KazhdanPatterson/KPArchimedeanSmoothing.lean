import Langlands.Covering.KazhdanPatterson.KPRapidHilbertSchmidt
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassReduction

/-! # Rapid trace decay by archimedean convolution factorization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean
open Langlands.Analysis Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "G" => InfiniteAdelicGL K n

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)] (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

private theorem integrated_sum {r : ℕ} (π : G →* (H →L[ℂ] H)) (hπ : IsUnitaryRepresentation π)
    (f : SmoothCompactKernel K n) (a b : Fin r → SmoothCompactKernel K n)
    (hf : ∀ g, f.val.val g = ∑ i, ∫ y, (a i).val.val y * (b i).val.val (y⁻¹ * g) ∂m) :
    integratedKernel m π hπ f = ∑ i, integratedKernel m π hπ (a i) ∘L integratedKernel m π hπ (b i) := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  have hn (g : G) (z : H) : ‖π g z‖ = ‖z‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ.2 g) z
  have hm (z : H) : AEStronglyMeasurable (fun g => π g z) m :=
    (hπ.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hi (c : SmoothCompactKernel K n) : Integrable c.val.val m :=
    (ArchimedeanGL.continuous K n c.val).integrable_of_hasCompactSupport c.property
  let w (i : Fin r) (g : G) := ∫ y, (a i).val.val y * (b i).val.val (y⁻¹ * g) ∂m
  have hw (i : Fin r) : ∃ h : Integrable (w i) m,
      integratedIsometricAction m π hn hm (w i) h =
        integratedKernel m π hπ (a i) ∘L integratedKernel m π hπ (b i) :=
    integratedActionConvolution G H m π hn hm _ _ (hi (a i)) (hi (b i))
  choose h e using hw
  apply ContinuousLinearMap.ext
  intro z
  rw [integratedKernel_isIntegratedOperator m π hπ f z]
  simp only [hf,Finset.sum_smul,← e,sum_apply,integratedIsometricAction_apply]
  exact integral_finsetSum _ (fun i _ => isometricActionIntegrand_integrable m π hn hm (w i) (h i) z)

private theorem integrated_comm (π : G →* (H →L[ℂ] H)) (hπ : IsUnitaryRepresentation π)
    (P : H →L[ℂ] H) (hp : ∀ g, P ∘L π g = π g ∘L P) (f : SmoothCompactKernel K n) :
    P ∘L integratedKernel m π hπ f = integratedKernel m π hπ f ∘L P := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  have hn (g : G) (z : H) : ‖π g z‖ = ‖z‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ.2 g) z
  have hm (z : H) : AEStronglyMeasurable (fun g => π g z) m :=
    (hπ.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hi : Integrable f.val.val m :=
    (ArchimedeanGL.continuous K n f.val).integrable_of_hasCompactSupport f.property
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply,integratedKernel,integratedIsometricAction_apply]
  rw [← P.integral_comp_comm (isometricActionIntegrand_integrable m π hn hm _ hi z)]
  exact integral_congr_ae (Eventually.of_forall fun g => by
    dsimp only
    rw [map_smul,← ContinuousLinearMap.comp_apply,hp,ContinuousLinearMap.comp_apply])

variable (π : E → (InfiniteAdelicGL K n) →* (H →L[ℂ] H)) (hπ : ∀ x, IsUnitaryRepresentation (π x))

/-- Archimedean integration after a parameter-dependent operator such as a
finite-place test or a level projector. -/
def kpSmoothedKernel (T : E → H →L[ℂ] H) (f : SmoothCompactKernel K n) (x : E) : H →L[ℂ] H :=
  integratedKernel m (π x) (hπ x) f ∘L T x

namespace kpSmoothedKernel

variable (P Q : E → H →L[ℂ] H) (hp : ∀ x g, P x ∘L π x g = π x g ∘L P x)

include hp in
/-- The left test can be localized near the identity and the right test kept
inside the original support. The same finite decomposition works at every parameter. -/
theorem factor {U : Set G} (hu : U ∈ 𝓝 1) (f : SmoothCompactKernel K n) :
    ∃ (r : ℕ) (a b : Fin r → SmoothCompactKernel K n),
      (∀ i, tsupport (a i).val.val ⊆ U ∧ tsupport (b i).val.val ⊆ tsupport f.val.val) ∧
      kpSmoothedKernel m π hπ (fun x => P x ∘L Q x) f =
        ∑ i, fun x => kpSmoothedKernel m π hπ P (a i) x ∘L kpSmoothedKernel m π hπ Q (b i) x := by
  obtain ⟨r,a,b,h,hf⟩ := SmoothCompactKernel.exists_eq_sum_convolution K n m hu f
  refine ⟨r,a,b,h,?_⟩
  funext x
  apply ContinuousLinearMap.ext
  intro z
  simp only [kpSmoothedKernel,Finset.sum_apply,integrated_sum m (π x) (hπ x) f a b hf,
    ContinuousLinearMap.comp_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he := DFunLike.congr_fun (integrated_comm m (π x) (hπ x) (P x) (hp x) (b i)) (Q x z)
  exact congrArg (integratedKernel m (π x) (hπ x) (a i)) he.symm

variable [NormedAddCommGroup E]

include hp in
/-- Hilbert–Schmidt estimates for the two localized actions imply rapid trace
pairing bounds for the full test. -/
theorem rapid {U : Set G} (hu : U ∈ 𝓝 1) (f : SmoothCompactKernel K n)
    (ha : ∀ a : SmoothCompactKernel K n, tsupport a.val.val ⊆ U →
      kpSmoothedKernel m π hπ P a ∈ kpRapidHilbertSchmidt E H)
    (hb : ∀ b : SmoothCompactKernel K n, tsupport b.val.val ⊆ tsupport f.val.val →
      kpSmoothedKernel m π hπ Q b ∈ kpRapidHilbertSchmidt E H) :
    kpSmoothedKernel m π hπ (fun x => P x ∘L Q x) f ∈ kpRapidTrace E H := by
  obtain ⟨r,a,b,h,he⟩ := factor m π hπ P Q hp hu f
  rw [he]
  exact Submodule.sum_mem _ fun i _ => kpRapidTrace_of_comp (ha _ (h i).1) (hb _ (h i).2)

include hp in
/-- The projector on the left may be removed when it fixes the range of the
finite test. -/
theorem rapid_of_fixed (he : ∀ x, P x ∘L Q x = Q x)
    (ha : ∀ a, kpSmoothedKernel m π hπ P a ∈ kpRapidHilbertSchmidt E H)
    (hb : ∀ b, kpSmoothedKernel m π hπ Q b ∈ kpRapidHilbertSchmidt E H)
    (f : SmoothCompactKernel K n) : kpSmoothedKernel m π hπ Q f ∈ kpRapidTrace E H := by
  have h := rapid m π hπ P Q hp (U := Set.univ) univ_mem f (fun a _ => ha a) (fun b _ => hb b)
  simpa only [he] using h

end kpSmoothedKernel
end Langlands.KazhdanPatterson
