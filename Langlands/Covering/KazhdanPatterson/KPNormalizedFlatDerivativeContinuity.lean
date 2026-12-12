import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatChartModels

/-! Supremum-norm continuity of compact derivative coordinates of normalized flat sections. -/

noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω₀ ω₁ : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "M" => ArchimedeanMatrix K r
local notation "V" => (Fin r → ℂ)
local notation "hp" => kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ

private abbrev derivativeStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

omit [Finite A] in
include hN hω hl hχ hχinv hΛ in
/-- The height-untwisted normalized values on the entire strip share a finite level. -/
theorem IsKPNormalizedIntertwiningFamily.eventually_right_invariant_kpNormalizedFlatSection
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ S ω₀)
    {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F) :
    ∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (P k) = 1 →
      ∀ ν ∈ derivativeStrip n l, ∀ g : E,
        kpNormalizedFlatSection D N w F ν (g * k) = kpNormalizedFlatSection D N w F ν g := by
  filter_upwards [hN.eventually_right_invariant_flatValue hω hl hχ hχinv hΛ w hf hF,
    eventually_mem_standardCompact (kpNumberFieldAdelicProjection_continuous D hOpen hπ)]
    with k hk hcompact
  intro hkinf ν hν g
  have hinv : (fun x => N w (F ν) (x * k)) = N w (F ν) := funext (hk hkinf ν hν)
  have heq := flatBorelFamily_comp_right_of_mem_standardCompact P (-kpWeylParameter w ν)
    (N w (F ν)) (hcompact hkinf)
  rw [hinv] at heq
  exact (congrFun heq g).symm

include hOpen hπ hA hσ

/-- Restricting any enveloping derivative of the untwisted normalized values to
compact cover sets gives a continuous family in the supremum norm. -/
def KPNormalizedFlatDerivativeContinuityStatement : Prop :=
  have := ‹Finite A›;
  ∀ (w : Equiv.Perm (Fin r)) {f : E → ℂ} (_hf : f ∈ S ω₀)
    (Q : Compacts V) (_hQ : (Q : Set V) ⊆ derivativeStrip n l)
    (hsec : ∀ ν : Q, kpNormalizedFlatSection D N w (flatBorelFamily P f) (ν : V) ∈ S ω₁)
    (d : EnvelopingAlgebra K r) (C : Compacts E),
    letI := D.adelic_isTopologicalGroup hOpen
    Continuous (fun ν : Q => compactEnvelopingCoordinate hp
      (hsec ν).1.2.1 (hsec ν).1.2.2.1 d C)

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.continuous_kpNormalizedFlatDerivative :
    KPNormalizedFlatDerivativeContinuityStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀) (ω₁ := ω₁) (N := N) (l := l) := by
  intro w f hf Q hQ hsec d C
  let := D.adelic_isTopologicalGroup hOpen
  let φ (ν : Q) := kpNormalizedFlatSection D N w (flatBorelFamily P f) (ν : V)
  have hφ (ν : Q) : IsArchimedeanSmooth P (φ ν) := (hsec ν).1.2.1
  let L : Set E := {k | AdelicGL.infinite K r (P k) = 1 →
    ∀ ν : Q, ∀ g : E, φ ν (g * k) = φ ν g}
  have hL : L ∈ 𝓝 (1 : E) :=
    (hN.eventually_right_invariant_kpNormalizedFlatSection hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f)).mono fun _ hk hkinf ν => hk hkinf ν (hQ ν.property)
  obtain ⟨s, lift, hs, hs1, hsu, hLift, hLift1, hProj⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  intro p
  let a := p.2
  let j := (kpRelativeArchimedeanCoordinate D hOpen hπ a.val).comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(C, E))
  let U : Set C := {b | j b ∈ s ∧
    ∃ k ∈ L, AdelicGL.infinite K r (P k) = 1 ∧ a.val * lift (j b) * k = b.val}
  have hU : U ∈ 𝓝 a :=
    continuousAt_subtype_val.preimage_mem_nhds
      (eventually_kpArchimedean_decomposition D hOpen hπ hs hs1 hLift hLift1 hProj hL a.val)
  obtain ⟨H, hH, hHval⟩ := hN.exists_smooth_normalizedFlatChartModel hμ hω hl hχ hχinv hΛ
    w hf hs hs1 hsu hLift hLift1 hProj Q hQ a.val
  have hFchart : ContDiffOn ℝ ∞ (fun z : ℝ × M => H z.2) (univ ×ˢ s) :=
    hH.comp contDiff_snd.contDiffOn fun _ hz => hz.2
  obtain ⟨G, hG, hGval⟩ := archimedeanParameterEnvelopingModels (K := K) (r := r)
    univ s isOpen_univ hs _ hFchart d
  have hbase : (0, j p.2) ∈ (univ : Set ℝ) ×ˢ s := ⟨mem_univ _, (mem_of_mem_nhds hU).1⟩
  have hmodelCont : ContinuousAt (fun z : Q × C => G (0, j z.2) z.1) p := by
    have hcoord : Continuous (fun z : Q × C => ((0 : ℝ), j z.2)) :=
      continuous_const.prodMk (j.continuous.comp continuous_snd)
    have hGat := (hG.continuousOn _ hbase).continuousAt ((isOpen_univ.prod hs).mem_nhds hbase)
    have hGc : ContinuousAt (fun z : Q × C => G (0, j z.2)) p :=
      hGat.comp (f := fun z : Q × C => (0, j z.2)) hcoord.continuousAt
    exact continuous_eval.continuousAt.comp (hGc.prodMk continuous_fst.continuousAt)
  change ContinuousAt (fun z : Q × C => envelopingDerivative P d (φ z.1) z.2.val) p
  refine hmodelCont.congr ?_
  have hnear : ∀ᶠ z : Q × C in 𝓝 p, z.2 ∈ U := continuous_snd.continuousAt.preimage_mem_nhds hU
  filter_upwards [hnear] with z hz
  obtain ⟨hzs, k, hk, hkinf, hdecomp⟩ := hz
  obtain ⟨y, hy⟩ := hsu hzs
  have hy' : (y : M) ∈ s := hy.symm ▸ hzs
  obtain ⟨ψ, hψ, hψD⟩ :=
    exists_chartGerm_of_isArchimedeanSmooth D hOpen hπ (hφ z.1) hs hLift hProj a.val y hy'
  have hgerm : (fun x => ContinuousMap.evalCLM ℂ z.1 (H x)) =ᶠ[𝓝 (y : M)]
      coordinateExtension K r ψ := by
    filter_upwards [hs.mem_nhds hy', hψ] with x hx hxψ
    exact (hHval x hx z.1).trans hxψ
  have hval := hGval 0 (mem_univ _) y hy' (ContinuousMap.evalCLM ℂ z.1) ψ hgerm
  have htrans : (fun e => φ z.1 (e * k)) = φ z.1 := funext (hk hkinf z.1)
  have hcov := envelopingDerivative_comp_mul_right (hp).isOpenMap (hφ z.1) d k (a.val * lift (j z.2))
  rw [htrans, hkinf, envelopingConjugation_one, hdecomp] at hcov
  change envelopingDerivative P d (φ z.1) (a.val * lift (j z.2)) =
    envelopingDerivative P d (φ z.1) z.2.val at hcov
  change G (0, (y : M)) z.1 = coordinateExtension K r (envelopingAction K r d ψ) (y : M) at hval
  calc
    G (0, j z.2) z.1 = G (0, (y : M)) z.1 := by rw [hy]
    _ = coordinateExtension K r (envelopingAction K r d ψ) (y : M) := hval
    _ = envelopingDerivative P d (φ z.1) z.2.val := by rw [← hψD, hy, hcov]

end Langlands.KazhdanPatterson
