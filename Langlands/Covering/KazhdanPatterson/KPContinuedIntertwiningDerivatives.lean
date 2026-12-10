import Langlands.Covering.KazhdanPatterson.KPReducedWordJetContinuity
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitCoordinates
import Langlands.Covering.KazhdanPatterson.KPIntertwiningContinuationLevel
import Langlands.Covering.KazhdanPatterson.KPArchimedeanCell
import Langlands.Covering.GenuineChartEnvelopingContinuity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Joint continuity of the archimedean derivatives of a continued intertwiner -/

noncomputable section

open Filter MeasureTheory Metric NumberField Set TopologicalSpace
open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL
open Langlands.Global.PrimitiveAdelicHeight
open scoped Classical ContDiff Distributions Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K]
  {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => Fin r → ℂ
local notation "Ω" => kpPowerCenterPreimage D c →* ℂˣ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "Intertwining" =>
  borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
local notation "M₀" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, M₀)
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "pr∞" => AdelicGL.infinite K r
local notation "base" => fun x : M₀ => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩

/-- The purely finite subgroup over the standard compact that fixes the input and every
regular output of the continuation. -/
def kpIntertwiningCommonLevel (f : E → ℂ) (M : V → E → ℂ) (Dom : Set V) : Subgroup E :=
  (((pr∞).toMonoidHom.comp p).ker ⊓ (standardCompact K r).comap p) ⊓
    { carrier := {k | (∀ g, f (g * k) = f g) ∧ ∀ ν ∈ Dom, ∀ g, M ν (g * k) = M ν g}
      one_mem' := ⟨fun g => by rw [mul_one], fun ν hν g => by rw [mul_one]⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨fun g => by rw [← mul_assoc, hb.1, ha.1],
          fun ν hν g => by rw [← mul_assoc, hb.2 ν hν, ha.2 ν hν]⟩
      inv_mem' := fun {a} ha =>
        ⟨fun g => by simpa only [inv_mul_cancel_right] using (ha.1 (g * a⁻¹)).symm,
          fun ν hν g => by
            simpa only [inv_mul_cancel_right] using (ha.2 ν hν (g * a⁻¹)).symm⟩ }

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The common subgroup contains a neighbourhood of the identity in the purely finite subgroup. -/
theorem eventually_mem_kpIntertwiningCommonLevel {f : E → ℂ} {M : V → E → ℂ} {Dom : Set V}
    (hp : Continuous p) (hf : HasFiniteLevel p f) (hM : HasUniformFiniteLevel p M Dom) :
    ∀ᶠ k in 𝓝 (1 : E), pr∞ (p k) = 1 → k ∈ kpIntertwiningCommonLevel D f M Dom := by
  unfold HasUniformFiniteLevel at hM
  filter_upwards [eventually_mem_standardCompact hp, hf, hM] with k hkc hkf hkM hkinf
  exact ⟨⟨hkinf, hkc hkinf⟩, hkf hkinf, hkM hkinf⟩

private theorem contMDiffOn_unitsChart_symm :
    ContMDiffOn 𝓘∞ 𝓘∞ ∞ (unit : M₀ → G∞) (matrixUnitDomain K r) :=
  contMDiffOn_isOpenEmbedding_symm (I := 𝓘∞) Units.isOpenEmbedding_val

include hOpen hπ hA hσ in
/-- On its regular domain, a continued intertwiner on an individual smooth finite-level
section is jointly continuous with the cover point after every archimedean derivative. -/
theorem continuous_kpContinuation_envelopingDerivative [Finite A]
    {ε : A →* ℂˣ} {ω₀ : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
    (hCoroot : ∀ (i j : Fin r) (hij : i ≠ j), ∃ η : Ideles K →* kpPowerCenterPreimage D c,
      ∀ a, η a = kpAdelicPowerCoroot D c hij a)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ S ω₀)
    (M : V → E → ℂ) (Dom : Set V)
    (hM : ∀ g, Meromorphic.IsMeromorphicOn 𝓘(ℂ, V) (fun ν => M ν g) Dom)
    (hMs : ∀ ν ∈ Dom, IsArchimedeanSmooth p (M ν))
    (hMc : IsKPIntertwiningContinuation p (Intertwining μ w) w f M)
    (a : EnvelopingAlgebra K r) :
    Continuous (fun z : Dom × E => envelopingDerivative p a (M z.1.val) z.2) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨_, hfs, hfL, _⟩ := (mem_borelInducedFunctions p _ (kpPowerCenterPreimage D c)
    (kpPowerCenterPreimage_le_borelPreimage D c) ω₀ f).mp (Submodule.mem_inf.mp hf).1
  have hlevel := hMc.hasUniformFiniteLevel hM hp.continuous hfL
  let J := kpIntertwiningCommonLevel D f M Dom
  have hJ := eventually_mem_kpIntertwiningCommonLevel D hp.continuous hfL hlevel
  have hJstd (k : J) : p k.val ∈ standardCompact K r := k.property.1.2
  have hJf (k : J) (g : E) : f (g * k.val) = f g := k.property.2.1 g
  let : LocallyCompactSpace (FiniteAdeles K) := finiteAdeles_locallyCompactSpace K
  let : SecondCountableTopology (FiniteAdeles K) := finiteAdeles_secondCountableTopology K
  let := hμ.1
  let μFin : Measure (FiniteAdeles K) := Measure.addHaar
  let : μFin.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  obtain ⟨b, hb, hSplit⟩ :=
    exists_map_adeleCoordinateSplit_eq_smul_prod μ (infiniteAdeleLebesgue K) μFin
  obtain ⟨P, hPpos, hPexp⟩ := exists_kpReducedWordChartProfiles D c hOpen hπ hA σ hσ
    hω hl hCoroot J hJ hJstd μ hμ μFin hb hSplit w
  obtain ⟨s, lift, hs, hs1, hsu, hLift, hLift1, hProj⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hs1)
  let t := ball (1 : M₀) (δ / 4)
  let L : Compacts M₀ := ⟨closedBall 1 (δ / 2), isCompact_closedBall _ _⟩
  have hLs : (L : Set M₀) ⊆ s := fun x hx =>
    hδs (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))
  have htL : t ⊆ (L : Set M₀) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := ball (1 : M₀) (δ / 2))
      (t := closedBall 1 (δ / 4)) isOpen_ball isClosed_closedBall
      (fun x hx => lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))
  have hχL : tsupport χ ⊆ (L : Set M₀) := by
    rw [tsupport, hχsupp]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  unfold HasUniformFiniteLevel at hlevel
  apply continuous_envelopingDerivative_of_testFunctions hp (fun ν : Dom => M ν.val)
    (fun ν => hMs _ ν.property) (hlevel.mono fun k hk hkinf ν g => hk hkinf _ ν.property g)
    hs isOpen_ball (mem_ball_self (by positivity)) (htL.trans hLs) hsu hLift hLift1 hProj L
  intro g
  let F (ν : Dom) : 𝓓_{L}(M₀, ℂ) :=
    ⟨fun x => χ x • M ν.val (g * lift x), by
      simp only [Complex.real_smul]
      exact contDiff_ofReal_mul_of_tsupport_subset hχ
        ((hMs _ ν.property).contDiffOn_comp_archimedeanLift hs
          ((contMDiffOn_unitsChart_symm (K := K) (r := r)).mono hsu) hLift hProj g)
        hs (hχL.trans hLs),
      fun x hx => by
        change χ x • M ν.val (g * lift x) = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχL h)), zero_smul]⟩
  refine ⟨F, ?_, fun ν x hx => ?_⟩
  · let Q (x : M₀) := g * lift x * g⁻¹
    let b (x : M₀) := coords (pr∞ (p g)) * unit x * (coords (pr∞ (p g)))⁻¹
    have hQ : ContinuousOn Q s := (continuousOn_const.mul hLift).mul continuousOn_const
    have hB : ContMDiffOn 𝓘∞ 𝓘∞ ∞ b s :=
      (contMDiffOn_const.mul ((contMDiffOn_unitsChart_symm (K := K) (r := r)).mono hsu)).mul
        contMDiffOn_const
    have hP (x : M₀) (hx : x ∈ s) :
        p (Q x) = AdelicGL.ofInfinite K r ((coords).symm (b x)) := by
      apply (AdelicGL.split K r).injective
      apply Prod.ext
      · change pr∞ (p (Q x)) = pr∞ (AdelicGL.ofInfinite K r ((coords).symm (b x)))
        simp only [Q, b, map_mul, map_inv, hProj x hx,
          AdelicGL.infinite_ofInfinite, ContinuousMulEquiv.symm_apply_apply]
      · change AdelicGL.finite K r (p (Q x)) =
          AdelicGL.finite K r (AdelicGL.ofInfinite K r ((coords).symm (b x)))
        simp only [Q, map_mul, map_inv, hProj x hx,
          AdelicGL.finite_ofInfinite, mul_one, mul_inv_cancel]
    let F' (ν : V) : 𝓓_{L}(M₀, ℂ) := if hν : ν ∈ Dom then F ⟨ν, hν⟩ else 0
    have hF' : ContinuousOn F' Dom := by
      apply continuousOn_testFunction_of_compactJets L F'
      intro m
      obtain ⟨Jm, hJm, heval⟩ := exists_continuousOn_kpContinuationCutoffJet D hOpen hπ hA σ hσ
        P w hfs μ hPpos
        (fun ν hν hreg => (hPexp f hf hJf ν hν hreg).2.2)
        M Dom hM hMs hMc g hs hQ hB hP L m hχ (hχL.trans hLs) hχL
      refine ⟨Jm, hJm, fun ν hν x => ?_⟩
      rw [heval ν hν, show F' ν = F ⟨ν, hν⟩ by simp [F', hν]]
      change χ x • M ν (Q x * g) = χ x • M ν (g * lift x)
      simp [Q, mul_assoc]
    apply hF'.domRestrict.congr
    intro ν
    change F' ν.val = F ν
    simp [F', ν.property]
  · change χ x • M ν.val (g * lift x) = M ν.val (g * lift x)
    rw [(hχone x).mp (ball_subset_closedBall hx), one_smul]

end Langlands.KazhdanPatterson
