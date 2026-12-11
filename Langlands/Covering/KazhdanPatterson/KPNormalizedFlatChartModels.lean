import Langlands.Analysis.BanachProductCoordinateSmoothness
import Langlands.Covering.KazhdanPatterson.KPFlatChartRightTranslation
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatJointEvaluation
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatSmoothness

/-!
# Supremum-norm models of normalized flat sections in lifted charts
-/

noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL
open NormalizedTwoCocycle.Extension (projection)

private def compactDiagonal (Q : Type*) [TopologicalSpace Q] [CompactSpace Q] :
    C(Q, C(Q, ℂ)) →L[ℂ] C(Q, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun q => f q q, continuous_eval.comp (f.continuous.prodMk continuous_id)⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
    1 fun f => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro q
      exact (ContinuousMap.norm_coe_le_norm (f q) q).trans (ContinuousMap.norm_coe_le_norm f q)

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
  {ω₀ : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "V" => (Fin r → ℂ)
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "base" => fun x : M => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))
local notation "sectionLevel" L:arg => kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen)
  (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L
local notation "derivativeCoordinates" L:arg b:arg C:arg => kpSectionDerivativeCoordinates (D := D)
  (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L b C

private abbrev normalizedChartStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

include hOpen hπ hA hσ

/-- In a lifted archimedean chart, the untwisted normalized flat values on a
compact subset of the strip have a smooth model valued in continuous functions. -/
def KPNormalizedFlatChartModelsStatement : Prop :=
  have := ‹Finite A›;
  ∀ (w : Equiv.Perm (Fin r)) {f : E → ℂ} (_hf : f ∈ S ω₀)
    {s : Set M} (_hs : IsOpen s) (_hs1 : (1 : M) ∈ s) (_hsu : s ⊆ matrixUnitDomain K r)
    {lift : M → E} (_hLift : ContinuousOn lift s) (_hLift1 : lift 1 = 1)
    (_hProj : ∀ x ∈ s, P (lift x) = base x)
    (Q : Compacts V) (_hQ : (Q : Set V) ⊆ normalizedChartStrip n l) (g : E),
    ∃ H : M → C(Q, ℂ), ContDiffOn ℝ ∞ H s ∧
      ∀ x ∈ s, ∀ ν : Q, H x ν =
        kpNormalizedFlatSection D N w (flatBorelFamily P f) (ν : V) (g * lift x)

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.exists_smooth_normalizedFlatChartModel :
    KPNormalizedFlatChartModelsStatement (D := D) (c := c) (hOpen := hOpen) (hπ := hπ)
      (hA := hA) (hσ := hσ) (ω₀ := ω₀) (N := N) (l := l) := by
  intro w f hf s hs hs1 hsu lift hLift hLift1 hProj Q hQ g
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hLevel⟩ :=
    exists_commonFiniteLevel_flatBorelRightTranslate hf.1.2.2.1 hProj hOpen hπ
  obtain ⟨ι, _, b, hOne, hspan⟩ := exists_kpSectionDerivativeSpanningFamily (K := K) (r := r)
  let C := kpSectionCompactExhaustion (D := D) (hOpen := hOpen) (hπ := hπ)
  let := kpSectionDerivativeTopology (D := D) (c := c) (hOpen := hOpen)
    (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L b C
  let J : (sectionLevel L) →L[ℝ] ∀ i : ι × ℕ, C((⟨C i.2, C.isCompact i.2⟩ : Compacts E), ℂ) :=
    ⟨(derivativeCoordinates L b C).restrictScalars ℝ, continuous_induced_dom⟩
  have hJ : IsInducing J := (isEmbedding_kpSectionDerivativeCoordinates L b C hOne).isInducing
  let orbit (z : V × M) : sectionLevel L := if hx : z.2 ∈ s then
    ⟨⟨flatBorelRightTranslate P z.1 (lift z.2) f,
      flatBorelRightTranslate_mem_kpEisensteinSections hf z.1 (lift z.2)⟩,
      fun k hk hkinf => hLevel k hk hkinf z.1 z.2 hx⟩
    else 0
  have horbit (z : V × M) (hx : z.2 ∈ s) :
      (orbit z).val.val = flatBorelRightTranslate P z.1 (lift z.2) f := by
    simp only [orbit, dite_eq_left hx]
  have hCoord (i : ι × ℕ) :
      ContDiffOn ℝ ∞ (fun z : V × M => J (orbit z) i) (univ ×ˢ s) := by
    refine (contDiffOn_kpCompactEnvelopingCoordinate_flatBorelRightTranslate
      (D := D) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀)
      hf hs hs1 hsu hLift hLift1 hProj (b i.1) ⟨C i.2, C.isCompact i.2⟩).congr ?_
    intro z hz
    ext y
    change envelopingDerivative P (b i.1) (orbit z).val.val y.val =
      envelopingDerivative P (b i.1) (flatBorelRightTranslate P z.1 (lift z.2) f) y.val
    rw [horbit z hz.2]
  let value : (sectionLevel L) →L[ℝ] C(Q, ℂ) :=
    ⟨(hN.flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L Q hQ w g).restrictScalars ℝ,
      hN.continuous_flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L b C hspan hL Q hQ w g⟩
  have hv := contDiffOn_banach_of_product_coordinates J hJ value orbit (univ ×ˢ s)
    (isOpen_univ.prod hs) hCoord
  let G (z : M × V) : C(Q, ℂ) := value (orbit (z.2, z.1))
  have hG : ContDiffOn ℝ ∞ G (s ×ˢ univ) :=
    hv.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  have hslice := contDiffOn_top_compactSlice hs isOpen_univ (subset_univ (Q : Set V)) hG
  let height (z : M × V) := borelIwasawaHeightCharacter (-kpWeylParameter w z.2) (P (g * lift z.1))
  have hu : ContMDiffOn 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (unit : M → G∞) s :=
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, M)) Units.isOpenEmbedding_val).mono hsu
  have hu' : ContMDiffOn 𝓘(ℝ, M × V) 𝓘(ℝ, M) ∞ (fun z : M × V => unit z.1) (s ×ˢ univ) :=
    hu.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : M × V → M)).contMDiff.contMDiffOn
      (fun _ hz => hz.1)
  have hν : ContDiff ℝ ∞ (fun z : M × V => kpWeylParameter w z.2) :=
    contDiff_pi.mpr fun i =>
      (contDiff_pi.mp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : M × V → V))) (w⁻¹ i)
  have hheight : ContDiffOn ℝ ∞ height (s ×ˢ univ) :=
    contDiffOn_borelIwasawaHeightCharacter_comp_archimedeanLift (p := P)
      hν.neg.contDiffOn hu' (A := fun z : M × V => lift z.1) (fun z hz => hProj z.1 hz.1) g
  let H (x : M) : C(Q, ℂ) :=
    compactSlice (Q : Set V) height x * compactDiagonal Q (compactSlice (Q : Set V) G x)
  refine ⟨H, (contDiffOn_top_compactSlice hs isOpen_univ (subset_univ (Q : Set V)) hheight).mul
    (((compactDiagonal Q).restrictScalars ℝ).contDiff.comp_contDiffOn hslice), ?_⟩
  intro x hx ν
  calc
    H x ν = height (x, (ν : V)) * G (x, (ν : V)) ν := by
      have h₁ := compactSlice_apply (subset_univ (Q : Set V)) hheight.continuousOn hx ν
      have h₂ := compactSlice_apply (subset_univ (Q : Set V)) hG.continuousOn hx ν
      exact congrArg₂ (· * ·) h₁ (congrArg (fun u : C(Q, ℂ) => u ν) h₂)
    _ = _ := by
      have hval := hN.flatEvaluationOnCompact_apply hμ hω hl hχ hχinv hΛ L Q hQ w g
        (orbit ((ν : V), x)) ν
      change height (x, (ν : V)) *
        hN.flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L Q hQ w g (orbit ((ν : V), x)) ν = _
      rw [hval, horbit _ hx, flatBorelFamily_flatBorelRightTranslate,
        hN.flatValue_rightTranslation hμ hω hl hχ hχinv hΛ hf w g (lift x) (hQ ν.property),
        kpNormalizedFlatSection, flatBorelFamily_eq_borelIwasawaHeightCharacter]

end Langlands.KazhdanPatterson
