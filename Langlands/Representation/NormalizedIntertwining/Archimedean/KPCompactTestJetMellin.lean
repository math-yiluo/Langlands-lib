import Langlands.Representation.NormalizedIntertwining.Archimedean.KPCompactSliceMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactTestJetAngleMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactTestJetPolarMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAngleLift

/-! # Kazhdan–Patterson rank-one integrals in finite test jets -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.KazhdanPatterson

open Langlands.Analysis (compactTestJetSpace compactTestJetEval compactTestJetSlice
  contDiffOn_compactTestJetSlice)
open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.TruncatedMellin (denominator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem contDiff_right_cutoff {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : Set V} (ht : IsOpen t) {F : X × V → ℂ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ t))
    {η : V → ℂ} (hη : ContDiff ℝ ∞ η) (hηt : tsupport η ⊆ t) :
    ContDiff ℝ ∞ (fun z : X × V => η z.2 * F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ t
  · exact (hη.contDiffAt.comp z contDiffAt_snd).mul
      (hF.contDiffAt ((isOpen_univ.prod ht).mem_nhds ⟨mem_univ _, hz⟩))
  · have hnot : z ∉ Prod.snd ⁻¹' tsupport η := fun h => hz (hηt h)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport η).preimage continuous_snd).isOpen_compl.mem_nhds hnot]
      with p hp
    have hzero : η p.2 = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [hzero]

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

section Cutoff

variable {X V : Type*}

/-- Multiply a lifted rank-one amplitude by a cutoff in the right chart variable. -/
def kpRankOneCutoffAmplitude (L : X → E) (B : V → E) (b : E) (φ : E → ℂ) (η : V → ℂ)
    (z : X × V) : ℂ :=
  η z.2 * kpRankOneChartAmplitude D L B b φ z

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

include hOpen in
private theorem contDiff_kpRankOneCutoffAmplitude
    {φ : E → ℂ} (hφ : letI := D.adelicTopology; IsArchimedeanSmooth p φ)
    {a : X → G∞} {a' : V → G∞} {t : Set V} (ht : IsOpen t)
    (ha : ContMDiff 𝓘(ℝ, X) 𝓘∞ ∞ a) (ha' : ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a' t)
    (L : letI := D.adelicTopology; C(X, E)) (B : letI := D.adelicTopology; C(V, E))
    (hL : ∀ x, p (L x) = include∞ ((coords).symm (a x)))
    (hB : ∀ y ∈ t, p (B y) = include∞ ((coords).symm (a' y)))
    (b : E) {η : V → ℂ} (hη : ContDiff ℝ ∞ η) (hηt : tsupport η ⊆ t) :
    ContDiff ℝ ∞ (kpRankOneCutoffAmplitude D L B b φ η) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  unfold kpRankOneCutoffAmplitude kpRankOneChartAmplitude
  apply contDiff_right_cutoff ht _ hη hηt
  simpa only [one_mul, mul_assoc] using
    hφ.contDiffOn_comp_archimedeanLift_mul isOpen_univ ht ha.contMDiffOn ha'
      L.continuous.continuousOn B.continuous.continuousOn (fun x _ => hL x) hB 1 b

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ V] in
private theorem kpRankOneCutoffAmplitude_eqOn_zero
    (L : X → E) (B : V → E) (b : E) (φ : E → ℂ) {η : V → ℂ}
    {C : Compacts V} (hηC : tsupport η ⊆ C) (x : X) :
    EqOn (fun y => kpRankOneCutoffAmplitude D L B b φ η (x, y)) 0 (C : Set V)ᶜ := by
  intro y hy
  have hz : η y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hηC h))
  simp [kpRankOneCutoffAmplitude, hz]

end Cutoff

section RealPlace

variable (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsReal w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

include hOpen hπ in
/-- A real-place integral with a right chart cutoff has a holomorphic numerator
in every fixed compactly supported finite jet norm. -/
theorem exists_kpRealRankOneNumerators_in_testJets
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∀ {φ : E → ℂ}, IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {t : Set V} (C : Compacts V),
        IsOpen t → ∀ {a : V → G∞} (B : C(V, E)), ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a t →
          (∀ y ∈ t, p (B y) = include∞ ((coords).symm (a y))) →
          ∀ (b : E) {η : V → ℂ}, ContDiff ℝ ∞ η → tsupport η ⊆ t → tsupport η ⊆ C →
          (∀ y, η y ≠ 0 → p (B y * b) ∈ standardCompact K r) → ∀ q N : ℕ,
            let u := kpRealRankOneParameter w e β
            ∃ H : (Fin r → ℂ) → compactTestJetSpace (F := ℂ) C q,
              DifferentiableOn ℂ H {ν | -((N + 1 : ℕ) : ℝ) < (u ν).re} ∧
              ∀ ν, 0 < (u ν).re → ∀ y,
                let f x := η y * kpRealRankOneKernel D w e W φ (B y * b) ν x
                Integrable f ∧ compactTestJetEval C q y (H ν) =
                  denominator (N + 1) (u ν) • ∫ x, f x := by
  let _ := D.adelicTopology
  obtain ⟨L, hL, hAmp⟩ := exists_kpRealRankOneCotangentAmplitude D c w e hOpen hπ hA h01 U W hW χ β hβ
  intro φ hφ hLaw V _ _ t C ht a B ha hB b η hη hηt hηC hb q N
  dsimp only
  let F := kpRankOneCutoffAmplitude D L B b φ η
  let u := kpRealRankOneParameter w e β
  have hF : ContDiff ℝ ∞ F :=
    contDiff_kpRankOneCutoffAmplitude D hOpen hφ ht (contMDiff_realPlaceAngleCompact w e) ha
      L B hL hB b hη hηt
  have hC := kpRankOneCutoffAmplitude_eqOn_zero D L B b φ hηC
  have hu : Differentiable ℂ u := by
    unfold u kpRealRankOneParameter kpPlaceCorootExponent
    fun_prop
  refine ⟨fun ν => compactTestJetAngleNumerator C q N hF hC (u ν),
    compactTestJetAngleNumerator_spec C q N hF hC hu (G := fun ν z =>
      η z.2 * kpRealRankOneKernel D w e W φ (B z.2 * b) ν z.1) ?_⟩
  intro ν _ y θ hθ
  by_cases h : η y = 0
  · simp [F, kpRankOneCutoffAmplitude, h]
  · have hh := hAmp hLaw (hb y h) ν θ hθ
    change η y * kpRealRankOneKernel D w e W φ (B y * b) ν _ = _ • F (θ, y)
    rw [hh]
    simp [F, u, kpRankOneCutoffAmplitude, kpRankOneChartAmplitude, smul_eq_mul, mul_left_comm]

end RealPlace

section ComplexPlace

variable (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsComplex w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

include hOpen hπ in
/-- A complex-place integral with a right chart cutoff has a holomorphic
numerator in every fixed compactly supported finite jet norm. -/
theorem exists_kpComplexRankOneNumerators_in_testJets
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∀ {φ : E → ℂ}, Continuous φ → IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {t : Set V} (C : Compacts V),
        IsOpen t → ∀ {a : V → G∞} (B : C(V, E)), ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a t →
          (∀ y ∈ t, p (B y) = include∞ ((coords).symm (a y))) →
          ∀ (b : E) {η : V → ℂ}, ContDiff ℝ ∞ η → tsupport η ⊆ t → tsupport η ⊆ C →
          (∀ y, η y ≠ 0 → p (B y * b) ∈ standardCompact K r) → ∀ q N : ℕ,
            let u := kpComplexRankOneParameter w e β
            ∃ H : (Fin r → ℂ) → compactTestJetSpace (F := ℂ) C q,
              DifferentiableOn ℂ H {ν | -((N + 1 : ℕ) : ℝ) < (2 * u ν).re} ∧
              ∀ ν, 0 < (u ν).re → ∀ y,
                let f z := η y * kpComplexRankOneKernel w e D W φ (B y * b) ν z
                Integrable f ∧ compactTestJetEval C q y (H ν) =
                  denominator (N + 1) (2 * u ν) • ∫ z, f z := by
  let _ := D.adelicTopology
  obtain ⟨L, hL, hAmp⟩ := exists_kpComplexRankOnePolarAmplitude w e D c hOpen hπ hA h01 U W hW χ β hβ
  obtain ⟨L', hL', hEq⟩ := exists_complexPlacePolarAngleLift w e
    (kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ) L hL
  intro φ hφ hSmooth hLaw V _ _ t C ht a B ha hB b η hη hηt hηC hb q N
  dsimp only
  let F := kpRankOneCutoffAmplitude D L B b φ η
  let F' := kpRankOneCutoffAmplitude D L' B b φ η
  let T (x : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin x.1, x.2)
  let u := kpComplexRankOneParameter w e β
  have hF' : ContDiff ℝ ∞ F' :=
    contDiff_kpRankOneCutoffAmplitude D hOpen hSmooth ht
      (contMDiff_complexPlaceSignedPolarAngleCompact w e) ha L' B hL' hB b hη hηt
  have hFF' (z : (ℝ × ℝ) × V) : F z = F' (T z.1, z.2) := by
    simp only [F, F', T, kpRankOneCutoffAmplitude, kpRankOneChartAmplitude, hEq]
  have hSlice (x : ℝ × ℝ) : ContDiff ℝ ∞ (fun y => F (x, y)) := by
    simp_rw [hFF']
    exact hF'.comp (contDiff_const.prodMk contDiff_id)
  have hC := kpRankOneCutoffAmplitude_eqOn_zero D L B b φ hηC
  have hC' := kpRankOneCutoffAmplitude_eqOn_zero D L' B b φ hηC
  have hJet := contDiffOn_compactTestJetSlice C q isOpen_univ hF'.contDiffOn (fun x _ => hC' x)
  have hT : Continuous T := (Real.continuous_arcsin.comp continuous_fst).prodMk continuous_snd
  have hJetEq : compactTestJetPolarAmplitude C q hSlice hC =
      (compactTestJetSlice C q (s := univ) hF'.contDiffOn (fun x _ => hC' x)) ∘ T := by
    funext x
    simp only [Function.comp_apply, compactTestJetPolarAmplitude, compactTestJetSlice, mem_univ,
      dite_true]
    congr 2
    exact funext fun y => hFF' (x, y)
  have hJetF : Continuous (compactTestJetPolarAmplitude C q hSlice hC) := by
    rw [hJetEq]
    exact (continuousOn_univ.mp hJet.continuousOn).comp hT
  let S := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hTS : ContDiffOn ℝ ∞ T S := by
    apply ContDiffOn.prodMk _ contDiff_snd.contDiffOn
    apply Real.contDiffOn_arcsin.comp contDiff_fst.contDiffOn
    intro x hx
    have hx' : x.1 ∈ Ioo (-1 : ℝ) 1 := hx.1
    simp [hx'.1.ne', hx'.2.ne]
  have hFS : ContDiffOn ℝ ∞ F (S ×ˢ univ) := by
    have hc : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × V => T z.1) (S ×ˢ univ) :=
      hTS.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
    exact (hF'.comp_contDiffOn (hc.prodMk contDiff_snd.contDiffOn)).congr (fun z _ => hFF' z)
  have hu : Differentiable ℂ u := by
    unfold u kpComplexRankOneParameter kpPlaceCorootExponent
    fun_prop
  refine ⟨fun ν => compactTestJetPolarNumerator C q N hSlice hC (u ν),
    compactTestJetPolarNumerator_spec C q N hSlice hC hJetF hFS hu
      (G := fun ν z => η z.2 * kpComplexRankOneKernel w e D W φ (B z.2 * b) ν z.1) ?_ ?_⟩
  · intro ν _ y
    exact (continuous_kpComplexRankOneKernel w e D hOpen hπ hA W hφ (B y * b) ν).const_mul (η y)
  · intro ν _ y s hs θ hθ
    by_cases h : η y = 0
    · simp [F, kpRankOneCutoffAmplitude, h]
    · have hh := hAmp hLaw (hb y h) ν s hs θ hθ
      change η y * kpComplexRankOneKernel w e D W φ (B y * b) ν _ = _ • F ((_, θ), y)
      rw [hh]
      simp [F, u, kpRankOneCutoffAmplitude, kpRankOneChartAmplitude, smul_eq_mul, mul_left_comm]

end ComplexPlace

end Langlands.KazhdanPatterson
