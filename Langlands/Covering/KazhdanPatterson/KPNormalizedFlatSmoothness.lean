import Langlands.Analysis.LocalSmoothCutoff
import Langlands.Analysis.ProductCoordinateScalarization
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCovariance
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningScalarCocycle
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatTranslation
import Langlands.Covering.KazhdanPatterson.KPSectionCompactDerivativeTopology

/-! # Archimedean smoothness of normalized flat values -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology commutatorElement

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open NormalizedTwoCocycle.Extension (projection)

universe u v
attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A] [Finite A]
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
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (ArchimedeanGL.unitsChart K r)
local notation "base" => fun x : M => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))
local notation "sectionLevel" L:arg => kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen)
  (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L
local notation "derivativeCoordinates" L:arg b:arg C:arg => kpSectionDerivativeCoordinates (D := D)
  (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L b C

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- In the normalization strip at parameter zero, the normalized operator sends
an inducing section to an archimedean-smooth function. -/
theorem IsKPNormalizedIntertwiningFamily.isArchimedeanSmooth_at_zero
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ S ω₀)
    (hzero : ∀ i j : Fin r, i < j → (n : ℝ) * (l j - l i) < 1) :
    IsArchimedeanSmooth P (N w f) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hz : ∀ i j : Fin r, i < j →
      (n : ℝ) * ((l j + ((0 : Fin r → ℂ) j).re) - (l i + ((0 : Fin r → ℂ) i).re)) < 1 := by
    simpa only [Pi.zero_apply, Complex.zero_re, add_zero] using hzero
  obtain ⟨s, lift, hs, hs1, hsu, hLift, hLift1, hProj⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  obtain ⟨ι, _, b, hOne, hspan⟩ := exists_kpSectionDerivativeSpanningFamily (K := K) (r := r)
  let C := kpSectionCompactExhaustion (D := D) (hOpen := hOpen) (hπ := hπ)
  let L : Set E := {k | AdelicGL.infinite K r (P k) = 1 → ∀ g, f (g * k) = f g}
  have hL : L ∈ 𝓝 (1 : E) := hf.1.2.2.1
  let := kpSectionDerivativeTopology (D := D) (c := c) (hOpen := hOpen)
    (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := ω₀) L b C
  let J : (sectionLevel L) →L[ℂ] ∀ i : ι × ℕ, C((⟨C i.2, C.isCompact i.2⟩ : Compacts E), ℂ) :=
    ⟨derivativeCoordinates L b C, continuous_induced_dom⟩
  have hJ : IsEmbedding (J.restrictScalars ℝ) :=
    isEmbedding_kpSectionDerivativeCoordinates L b C hOne
  let orbit (x : M) : sectionLevel L := if hx : x ∈ s then
    ⟨⟨fun z => f (z * lift x), rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf _⟩,
      fun k hk hfin z => by
        have harch : AdelicGL.finite K r (P (lift x)) = 1 := by
          rw [hProj x hx, AdelicGL.finite_ofInfinite]
        have hcomm := kpCommute_archimedean_finite D (lift x) k harch hfin
        change f ((z * k) * lift x) = f (z * lift x)
        rw [mul_assoc, ← hcomm.eq, ← mul_assoc]
        exact hk hfin (z * lift x)⟩
    else ⟨⟨f, hf⟩, fun _ hk => hk⟩
  have hOrbit (x : M) (hx : x ∈ s) : (orbit x).val.val = fun z => f (z * lift x) := by
    simp only [orbit, dite_eq_left hx]
  have hCoord (i : ι × ℕ) : ContDiffOn ℝ ∞ (fun x => J (orbit x) i) s := by
    refine (contDiffOn_kpCompactEnvelopingCoordinate_rightTranslate D hOpen hπ hf.1.2.1 hf.1.2.2.1
      (b i.1) ⟨C i.2, C.isCompact i.2⟩ hs hsu hLift hProj).congr ?_
    intro x hx
    ext z
    change envelopingDerivative P (b i.1) (orbit x).val.val z.val =
      envelopingDerivative P (b i.1) (fun y => f (y * lift x)) z.val
    rw [hOrbit x hx]
  intro g
  let value := (hN.flatValueEval hμ hω hl hχ hχinv hΛ w g 0).comp (sectionLevel L).subtype
  have hvalue (z : sectionLevel L) : value z = N w z.val.val g := by
    rw [show value z = hN.flatValueEval hμ hω hl hχ hχinv hΛ w g 0 z.val from rfl,
      hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hz, flatBorelFamily_zero]
  have hcont : Continuous value := by
    have h := hN.continuous_kpSectionFlatValue hμ hω hl hχ hχinv hΛ L b C hspan hL w g hz
    simp only [flatBorelFamily_zero] at h
    exact h.congr fun z => (hvalue z).symm
  let V : (sectionLevel L) →L[ℂ] ℂ := ⟨value, hcont⟩
  have hOrbitSmooth : ContDiffOn ℝ ∞ (fun x => N w f (g * lift x)) s := by
    have hScalar : ContDiffOn ℝ ∞ (fun x => V (orbit x)) s :=
      Langlands.Analysis.contDiffOn_scalar_of_product_embedding
        (J.restrictScalars ℝ) hJ (V.restrictScalars ℝ) (f := orbit) hCoord
    refine hScalar.congr ?_
    intro x hx
    change N w f (g * lift x) = value (orbit x)
    rw [hvalue, hOrbit x hx]
    simpa only [flatBorelFamily_zero] using
      (hN.flatValue_rightTranslation hμ hω hl hχ hχinv hΛ hf w g (lift x) hz).symm
  obtain ⟨Q, hQ, hQ1, hQs⟩ := exists_compact_subset hs hs1
  obtain ⟨a, _, ha, _, haSmooth⟩ := Langlands.Analysis.exists_contDiff_cutoff_smul hs hQ hQs hOrbitSmooth
  let slice : ArchimedeanGL.SmoothFunctions K r :=
    ⟨fun x => a (coords x).val • N w f (g * lift (coords x).val), by
      change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun x : ArchimedeanGL K r =>
        a (coords ((coords).symm x)).val • N w f (g * lift (coords ((coords).symm x)).val))
      simpa only [Function.comp_def, ContinuousMulEquiv.apply_symm_apply] using
        haSmooth.contMDiff.comp (Units.contMDiff_val (𝕜 := ℝ) (n := ∞))⟩
  refine ⟨slice, ?_⟩
  let chart (y : E) : M := (coords (AdelicGL.infinite K r (P y))).val
  have hchart : Tendsto chart (𝓝 (1 : E)) (𝓝 (1 : M)) := by
    have hc : Continuous chart := Units.continuous_val.comp
      ((coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp hp.continuous))
    exact hc.tendsto' 1 1 (by simp [chart])
  have hlift : Tendsto lift (𝓝 (1 : M)) (𝓝 (1 : E)) := by
    rw [← hLift1]
    exact ((hLift 1 hs1).continuousAt (hs.mem_nhds hs1)).tendsto
  obtain ⟨U, hU, hU1, hInj⟩ := hp.isLocallyInjective (1 : E)
  filter_upwards [hchart (isOpen_interior.mem_nhds hQ1),
    (hlift.comp hchart) (hU.mem_nhds hU1), hU.mem_nhds hU1] with y hyQ hyLift hyU
  intro x hx
  have hxy : chart y = (coords x).val := by
    change (coords (AdelicGL.infinite K r (P y))).val = (coords x).val
    rw [hx, AdelicGL.infinite_ofInfinite]
  have hpy : P (lift (chart y)) = P y := by
    rw [hProj _ (hQs (interior_subset hyQ)), hxy, hx]
    change AdelicGL.ofInfinite K r ((coords).symm (unit (coords x).val)) = _
    rw [show unit (coords x).val = coords x from (ArchimedeanGL.unitsChart K r).left_inv
      (x := coords x) (by trivial), ContinuousMulEquiv.symm_apply_apply]
  have heq : lift (chart y) = y := hInj hyLift hyU hpy
  change N w f (g * y) = a (coords x).val • N w f (g * lift (coords x).val)
  rw [← hxy, ha (interior_subset hyQ), Pi.one_apply, one_smul, heq]

variable
  (hroot : ∀ (η : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε η →
    ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c η i j χ)
  (hcomm : ∀ i j : Fin r, i ≠ j → ∀ (m m' : D.cocycle.Extension) (x y : Ideles K),
    kpNumberFieldAdelicProjection D m = kpCorootMatrix i j x →
    kpNumberFieldAdelicProjection D m' = kpCorootMatrix i j y → ⁅m, m'⁆ ^ (n * (n - 1) / 2) = 1)

include hN hμ hω hl hroot hcomm in
/-- A normalized flat value is archimedean smooth throughout the normalization strip. -/
theorem IsKPNormalizedIntertwiningFamily.isArchimedeanSmooth_flatValue
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ S ω₀)
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily P f F) {ν : Fin r → ℂ}
    (hν : ∀ i j : Fin r, i < j →
      (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1) :
    IsArchimedeanSmooth P (N w (F ν)) := by
  rw [hF.eq_flatBorelFamily]
  have hωtw := IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω ν
  have hltw := IsKPEisensteinExponent.twist D c hl ν
  obtain ⟨χtw, Λtw, hχtw, hχinv_tw, hΛtw⟩ :=
    exists_kpIntertwiningNormalizationFactors hA (hroot _ hωtw) hcomm
  exact hN.isArchimedeanSmooth_at_zero hμ hωtw hltw hχtw hχinv_tw hΛtw w
    (flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν) hν

/-- Remove the Borel height at the conjugate parameter from a normalized flat value. -/
def kpNormalizedFlatSection (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    (N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (w : Equiv.Perm (Fin r)) (F : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (ν : Fin r → ℂ) :
    D.cocycle.Extension → ℂ :=
  flatBorelFamily (kpNumberFieldAdelicProjection D) (N w (F ν)) (-kpWeylParameter w ν)

-- The local topologies are parameters of the normalized family.
set_option linter.unusedSectionVars false in
omit [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- Restoring the height at the conjugate parameter recovers the normalized flat value. -/
theorem flatBorelFamily_kpNormalizedFlatSection
    (w : Equiv.Perm (Fin r)) (F : (Fin r → ℂ) → E → ℂ) (ν : Fin r → ℂ) :
    flatBorelFamily P (kpNormalizedFlatSection D N w F ν) (kpWeylParameter w ν) = N w (F ν) := by
  funext g
  exact (eq_borelHeightCharacter_mul_flatBorelFamily_neg (N w (F ν)) (kpWeylParameter w ν)
    (exists_isBorelIwasawaDiagonal (P g)).choose_spec).symm

include hN hμ hω hl hχ hχinv hΛ hroot hcomm in
/-- In the normalization strip, the untwisted value is an inducing section for
the Weyl-conjugate character. -/
theorem IsKPNormalizedIntertwiningFamily.kpNormalizedFlatSection_mem_sections
    (w : Equiv.Perm (Fin r)) {ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω₀ ω₁)
    {f : E → ℂ} (hf : f ∈ S ω₀)
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily P f F) {ν : Fin r → ℂ}
    (hν : ∀ i j : Fin r, i < j →
      (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1) :
    kpNormalizedFlatSection D N w F ν ∈ S ω₁ := by
  have hsmooth := hN.isArchimedeanSmooth_flatValue hμ hω hl hroot hcomm w hf hF hν
  have hcov := hN.flatValueCovariance hω hl hχ hχinv hΛ w hf hF hμ hω₁
  exact (KPNormalizedFlatValueCovariance.mem_sections_iff w hcov hν).mpr
    (hsmooth.flatBorelFamily (-kpWeylParameter w ν))

end Langlands.KazhdanPatterson
