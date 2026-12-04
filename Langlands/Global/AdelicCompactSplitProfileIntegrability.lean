import Langlands.Global.AdelicSpectralLeviTestMajorant
import Langlands.Global.AdelicSplitProfileLeviPairing
import Langlands.Global.AdelicParabolicQuotientLeviPairing
import Langlands.Global.AdelicCuspidalCompactSliceDecay

/-! # Absolute convergence of the unfolded compact-height pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ComplexConjugate ENNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ParabolicIwasawaMeasure
  Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "a" => fam.a J
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "rel" => fam.relativeSplitPoint J
local notation "relP" => fam.relativeParabolicSplitPoint J
local notation "leviMap" => map F M G (l ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ p))
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "M₁" => normOneSubgroup F M
local notation "ΓP" => parabolicRationalNormOneSubgroup p
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "QP" => LeftCosetSpace ΓP
local notation "νP" => LeftCosetSpace.haarQuotientMeasure ΓP (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "νU" => Measure.restrict (AdelicSubgroupPoints.normalizedHaarMeasure F G U)
  (LeftCosetSpace.fundamentalDomain ΓU (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U))
local notation "νM" => Measure.restrict (Measure.haar : Measure M₁)
  (LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M))
local notation "density" => relativePositiveDensity p l a

local instance compactSplitProfileRadicalClosed : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ p)

/-- The Iwasawa density has finite mass on any compact set of relative split
coordinates for a Haar measure on the split group. -/
theorem relativePositiveDensity_measure_lt_top
    (da : Measure B) [da.IsHaarMeasure] {S : Set B} (hS : IsCompact S) :
    (da.withDensity density) S < ⊤ := by
  have : T2Space B := (fam.relativeSplitCoordinatesEquiv J).isEmbedding.t2Space
  let d (b : B) : ℝ := inverseModulus l (positivePointMap F M (fam.A J) a b.val)
  have hd : Continuous d := (continuous_inverseModulus l).comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := (hS.image hd).bddAbove
  rw [withDensity_apply _ hS.isClosed.measurableSet]
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal C ∂da := by
      apply setLIntegral_mono' hS.isClosed.measurableSet
      intro b hb
      exact ENNReal.ofReal_le_ofReal (hC ⟨b, hb, rfl⟩)
    _ = ENNReal.ofReal C * da S := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

set_option maxHeartbeats 3200000 in
/-- A compact-height parabolic section can be paired absolutely with a
continuous rationally invariant function of polynomial growth. One uses
a weighted cusp bound for its compact Levi slices, with the exponent
of growth of the test function. -/
theorem integrable_parabolicQuotient_compactSplitProfile
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (V : ContinuousRationalFunctions F G) {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hV : ∀ g, ‖evaluate F G V g‖ ≤ C * adelicHeight F G rho g ^ e)
    (f ψ : A → ℂ) (profile : B → ℂ) (hp : Continuous profile) (hS : HasCompactSupport profile)
    (hfm : Measurable f) (hf : IsLeftInvariantUnder F G (rationalImage F p) f)
    (hfU : ∀ u : AU, ∀ g, f (u.val * g) = f g) (hψ : IsSplitComponentEquivariant p l ψ)
    (hSlice : ∀ (m : M₁) (b : B) (k : K),
      f (leviMap m.val * (rel b * k.val)) = ψ (leviMap m.val * (rel b * k.val)) * profile b)
    (hdecay : fam.HasUniformCompactSliceBound J K rho ψ e) :
    Integrable (fun q : QP => f q.out.val * conj (evaluate F G V q.out.val)) νP := by
  classical
  have : T2Space B := (fam.relativeSplitCoordinatesEquiv J).isEmbedding.t2Space
  obtain ⟨D, -, hdecay⟩ := hdecay
  obtain ⟨da, hda, hsf, _, _, _, _, hMeasure⟩ := fam.relativeCorootIwasawaMeasure J hK
  let dB := da.withDensity density
  let dK := compactHaarProbability F G K hK.isCompact
  let X := (AU × (B × M₁)) × K
  let dX : Measure X := ((νU).prod (dB.prod (νM))).prod dK
  let coords := fam.characteristicShellCoordinates J hK
  let : SigmaFinite da := hsf
  let : da.IsHaarMeasure := hda
  let : SigmaFinite dB := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  let : IsFiniteMeasure νU := (fam.finiteMeasure_radicalLeviFundamentalDomains J).1
  let : IsFiniteMeasure νM := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  have hmp : MeasurePreserving coords dX νP := hMeasure
  let HS := tsupport profile
  let ht : Set X := (univ ×ˢ (HS ×ˢ univ)) ×ˢ univ
  have htMeas : MeasurableSet ht :=
    (MeasurableSet.univ.prod (hS.isClosed.measurableSet.prod MeasurableSet.univ)).prod MeasurableSet.univ
  have htFin : dX ht < ⊤ := by
    simp only [dX, ht]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_lt_top νU univ)
      (ENNReal.mul_lt_top (fam.relativePositiveDensity_measure_lt_top J da hS)
        (measure_lt_top νM univ))) (measure_lt_top dK univ)
  let A₁ := normOneSubgroup F G
  let L (g : A) := f g * conj (evaluate F G V g)
  let Q (q : QP) := L q.out.val
  have hInv (r : A) (hr : r ∈ rationalImage F p) (g : A) : L (r * g) = L g := by
    unfold L
    rw [hf _ hr]
    obtain ⟨q, rfl⟩ := rationalImage_le_rationalSubgroup p hr
    rw [evaluate_rational_mul F G]
  have hQm : Measurable Q := by
    apply measurable_comp_out ΓP (fun g : A₁ => L g.val)
    · exact (hfm.mul (Complex.continuous_conj.measurable.comp V.property.measurable)).comp
        measurable_subtype_coe
    · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ g
      exact hInv _ ⟨r, rfl⟩ g.val
  have hAt (u : AU) (b : B) (m : M₁) (k : K) :
      Q (coords ((u, (b, m)), k)) = L (u.val * (leviMap m.val * (rel b * k.val))) := by
    let z := fam.characteristicShellRepresentative J hK ((u, (b, m)), k)
    obtain ⟨r, hr, hOut⟩ := out_mk_eq_mul ΓP z
    have hr' : r.val ∈ rationalImage F p := by
      obtain ⟨_, ⟨g, rfl⟩, h⟩ := hr
      exact ⟨g, congrArg Subtype.val h⟩
    have hcomm : Commute (rel b) (leviMap m.val) := by
      unfold relativeSplitPoint
      exact (positivePointMap_commute F M (fam.A J) a
        (fam.isCompatible J).splitComponent.1.2 b.val m.val).map (leviMap)
    change L ((LeftCosetSpace.mk ΓP z).out.val) = _
    rw [hOut]
    change L (r.val * z.val) = _
    rw [hInv _ hr']
    show L (fam.characteristicShellRepresentative J hK ((u, (b, m)), k)).val = _
    rw [fam.characteristicShellRepresentative_val, hcomm.eq, mul_assoc u.val,
      mul_assoc (leviMap m.val)]
  obtain ⟨U₀, hU₀, hRep⟩ := fam.exists_compactRadicalRepresentatives_after_Levi J
  let H := adelicHeight F G rho
  have hH := continuous_adelicHeight F G rho hN
  have hH₀ (g : A) : 0 ≤ H g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  obtain ⟨A₀, hA₀⟩ := (hU₀.image (hH.comp continuous_subtype_val)).bddAbove
  have hRel : Continuous rel := (leviMap).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let g (b : B) (k : K) := rel b * k.val
  have hg : Continuous fun z : B × K => g z.1 z.2 :=
    (hRel.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨B₀, hB₀⟩ := ((hS.prod isCompact_univ).image (hH.comp hg)).bddAbove
  let R := max A₀ 1 * max B₀ 1
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans (le_max_right _ _))
    (zero_le_one.trans (le_max_right _ _))
  let weight (b : B) := fam.halfModulus J (relP b) * profile b
  have hRelP : Continuous relP := (map F M P l).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  have hw : Continuous weight :=
    ((InducedInnerProductIntegrable.continuous_parameterPower (halfModulusParameter F P)).comp hRelP).mul hp
  obtain ⟨B₁, hB₁⟩ := (hS.image hw.norm).bddAbove
  let D₀ := max B₁ 0
  let C₀ := D₀ * (C * R ^ e)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) (mul_nonneg hC (Real.rpow_nonneg hR _))
  have hIndicator : Integrable (ht.indicator fun _ => C₀ * D) dX :=
    (integrable_indicator_iff htMeas).mpr (integrableOn_const htFin.ne)
  have hPull : Integrable (Q ∘ coords) dX := by
    refine hIndicator.mono' ((hQm.comp hmp.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨⟨u, b, m⟩, k⟩ := x
    change ‖Q (coords ((u, (b, m)), k))‖ ≤ ht.indicator (fun _ => C₀ * D) ((u, (b, m)), k)
    rw [hAt]
    by_cases hb : b ∈ HS
    · have hbt : ((u, (b, m)), k) ∈ ht := ⟨⟨mem_univ _, hb, mem_univ _⟩, mem_univ _⟩
      rw [indicator_of_mem hbt]
      obtain ⟨m', hm', hmD⟩ := hdecay (LeftCosetSpace.mk ΓM m)
      obtain ⟨_, u', r, _, hu', hr, hq⟩ := hRep u m m' hm'
      have hShift : L (u'.val * (leviMap m'.val * g b k)) =
          L (u.val * (leviMap m.val * g b k)) := by rw [hq, hInv _ hr]
      have hfval : f (u'.val * (leviMap m'.val * g b k)) =
          ψ (leviMap m'.val * k.val) * weight b := by
        rw [hfU, hSlice, fam.splitComponentEquivariant_relativeLeviSlice J hψ]
        simp only [weight]
        ring
      have hHu : H u'.val ≤ max A₀ 1 := (hA₀ ⟨u', hu', rfl⟩).trans (le_max_left _ _)
      have hHg : H (g b k) ≤ max B₀ 1 :=
        (hB₀ ⟨(b, k), ⟨hb, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
      have hHe : H (u'.val * (leviMap m'.val * g b k)) ≤ R * H (leviMap m'.val) := by
        calc
          _ ≤ H u'.val * (H (leviMap m'.val) * H (g b k)) :=
            (adelicHeight_mul_le F G rho hN _ _).trans
              (mul_le_mul_of_nonneg_left (adelicHeight_mul_le F G rho hN _ _) (hH₀ _))
          _ ≤ max A₀ 1 * (H (leviMap m'.val) * max B₀ 1) :=
            mul_le_mul hHu (mul_le_mul_of_nonneg_left hHg (hH₀ _))
              (mul_nonneg (hH₀ _) (hH₀ _)) (zero_le_one.trans (le_max_right _ _))
          _ = _ := by unfold R; ring
      have hV' : ‖evaluate F G V (u'.val * (leviMap m'.val * g b k))‖ ≤
          (C * R ^ e) * H (leviMap m'.val) ^ e := by
        rw [mul_assoc, ← Real.mul_rpow hR (hH₀ _)]
        exact (hV _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH₀ _) hHe he) hC)
      change ‖L (u.val * (leviMap m.val * g b k))‖ ≤ _
      rw [← hShift]
      show ‖f (u'.val * (leviMap m'.val * g b k)) *
        conj (evaluate F G V (u'.val * (leviMap m'.val * g b k)))‖ ≤ _
      rw [hfval, norm_mul, norm_mul, Complex.norm_conj]
      calc
        _ ≤ (‖ψ (leviMap m'.val * k.val)‖ * D₀) *
            ((C * R ^ e) * H (leviMap m'.val) ^ e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            ((hB₁ ⟨b, hb, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
            hV' (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
        _ = C₀ * (‖ψ (leviMap m'.val * k.val)‖ * H (leviMap m'.val) ^ e) := by unfold C₀; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmD k) hC₀
    · have hzero : profile b = 0 := by
        by_contra hn
        exact hb (subset_closure hn)
      have hbt : ((u, (b, m)), k) ∉ ht := fun hx => hb hx.1.2.1
      have hL0 : L (u.val * (leviMap m.val * (rel b * k.val))) = 0 := by
        simp only [L]
        rw [hfU, hSlice, hzero, mul_zero, zero_mul]
      rw [indicator_of_notMem hbt, hL0, norm_zero]
  change Integrable Q νP
  rw [← hmp.map_eq]
  exact (integrable_map_measure hQm.aestronglyMeasurable hmp.measurable.aemeasurable).mpr hPull

set_option maxHeartbeats 2600000 in
/-- Joint absolute integrability of the split and spectral kernel at a
compact point. A family of moderate functions invariant under the rational
Levi is paired with an inducing cusp slice and a compact height profile. -/
theorem integrable_spectralLeviPairing_compactSplitProfile
    {X : Type*} [MeasurableSpace X] (dτ : Measure X) [SFinite dτ]
    (da : Measure B) [da.IsHaarMeasure] [SigmaFinite da]
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (T : X → A → ℂ) (hTm : Measurable fun z : X × A => T z.1 z.2)
    (hTinv : ∀ t, IsLeftInvariantUnder F G (rationalImage F (l ≫ p)) (T t))
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hT : ∀ t g, ‖T t g‖ ≤ C * adelicHeight F G rho g ^ e)
    (coeff : X → ℂ) (hc : Integrable coeff dτ)
    (ψ : A → ℂ) (hψ : Continuous ψ) (hψsplit : IsSplitComponentEquivariant p l ψ)
    (hψinv : IsLeftInvariantUnder F G (rationalImage F (l ≫ p)) ψ)
    (k : K) (hψdecay : fam.HasWeightedLeviTestBound J rho (fun m => ψ (leviMap m * k.val)))
    (profile : B → ℂ) (hp : Continuous profile) (hS : HasCompactSupport profile) :
    Integrable (fun z : B × X => conj (coeff z.2 *
      fam.leviPairing J (T z.2) (rel z.1 * k.val)
        (fun m => ψ (leviMap m * (rel z.1 * k.val)) * profile z.1)))
      ((da.withDensity density).prod dτ) := by
  classical
  have : T2Space B := (fam.relativeSplitCoordinatesEquiv J).isEmbedding.t2Space
  let dB := da.withDensity density
  let dW := dB.prod dτ
  let : SigmaFinite dB := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  let : IsFiniteMeasure νM := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let S := tsupport profile
  let g (b : B) := rel b * k.val
  let q (b : B) (m : AdelicGroupPoints F M) := leviMap m * g b
  let E (z : B × X) (m : M₁) :=
    T z.2 (q z.1 m.val) * conj (ψ (q z.1 m.val) * profile z.1)
  let L (w : (B × X) × M₁) :=
    conj (coeff w.1.2 * E w.1 w.2)
  let H := adelicHeight F G rho
  have hH₀ (x : A) : 0 ≤ H x := zero_le_one.trans (one_le_adelicHeight F G rho hN x)
  have hRel : Continuous rel := (leviMap).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  have hg : Continuous g := hRel.mul_const _
  let weight (b : B) := fam.halfModulus J (relP b) * profile b
  have hRelP : Continuous relP := (map F M P l).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  have hw : Continuous weight :=
    ((InducedInnerProductIntegrable.continuous_parameterPower (halfModulusParameter F P)).comp hRelP).mul hp
  obtain ⟨B₀, hB₀⟩ := (hS.image ((continuous_adelicHeight F G rho hN).comp hg)).bddAbove
  obtain ⟨D₀, hD₀⟩ := (hS.image hw.norm).bddAbove
  obtain ⟨D, hD, hRep⟩ := hψdecay e he
  let B₁ := max B₀ 1
  let D₁ := max D₀ 0
  let K₀ := D₁ * (C * B₁ ^ e)
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (le_max_right _ _)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (le_max_right _ _) (mul_nonneg hC (Real.rpow_nonneg hB₁ _))
  have hLeftInv (z : B × X) (r : M₁) (hr : r ∈ ΓM) (m : M₁) :
      E z (r * m) = E z m := by
    obtain ⟨y, rfl⟩ := hr
    have hq : q z.1 ((rationalNormOne F M y) * m).val =
        leviMap (rational F M y) * q z.1 m.val := by
      change leviMap (rational F M y * m.val) * g z.1 = _
      rw [map_mul, mul_assoc]
    have hmem : leviMap (rational F M y) ∈ rationalImage F (l ≫ p) := ⟨y, rfl⟩
    simp only [E, hq, hTinv z.2 _ hmem, hψinv _ hmem]
  have hArg : Measurable fun w : (B × X) × M₁ => q w.1.1 w.2.val :=
    ((leviMap).continuous.measurable.comp (measurable_subtype_coe.comp measurable_snd)).mul
      (hg.measurable.comp measurable_fst.fst)
  have hE (z : B × X) : Measurable (E z) :=
    (hTm.comp (measurable_const.prodMk
      (((leviMap).continuous.comp continuous_subtype_val).mul_const (g z.1)).measurable)).mul
      (Complex.continuous_conj.measurable.comp
        (((hψ.comp (((leviMap).continuous.comp continuous_subtype_val).mul_const (g z.1))).mul_const
          (profile z.1)).measurable))
  have hLm : AEStronglyMeasurable L (dW.prod νM) := by
    have hc' : AEStronglyMeasurable (fun w : (B × X) × M₁ => coeff w.1.2) (dW.prod νM) :=
      hc.aestronglyMeasurable.comp_snd.comp_fst
    refine Complex.continuous_conj.comp_aestronglyMeasurable (hc'.mul ?_)
    exact ((hTm.comp (measurable_fst.snd.prodMk hArg)).mul
      (Complex.continuous_conj.measurable.comp
        ((hψ.measurable.comp hArg).mul (hp.measurable.comp measurable_fst.fst)))).aestronglyMeasurable
  have hI : Integrable (S.indicator fun _ => K₀ * D) dB :=
    (integrable_indicator_iff hS.isClosed.measurableSet).mpr
      (integrableOn_const (fam.relativePositiveDensity_measure_lt_top J da hS).ne)
  have hDom : Integrable (fun w : (B × X) × M₁ =>
      (S.indicator (fun _ => K₀ * D) w.1.1) * ‖coeff w.1.2‖) (dW.prod νM) :=
    (hI.mul_prod hc.norm).comp_fst νM
  have hL : Integrable L (dW.prod νM) := by
    refine hDom.mono' hLm (Filter.Eventually.of_forall fun w => ?_)
    obtain ⟨⟨b, t⟩, m⟩ := w
    change ‖conj (coeff t * E (b, t) m)‖ ≤ S.indicator (fun _ => K₀ * D) b * ‖coeff t‖
    rw [Complex.norm_conj, norm_mul, mul_comm (‖coeff t‖)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hb : b ∈ S
    · rw [indicator_of_mem hb]
      obtain ⟨m', hm', hmB⟩ := hRep (LeftCosetSpace.mk ΓM m)
      have hR : m' * m⁻¹ ∈ ΓM := (LeftCosetSpace.mk_eq_mk_iff ΓM m m').mp hm'.symm
      have hM : m' = (m' * m⁻¹) * m := by group
      have hSame : E (b, t) m' = E (b, t) m := by
        calc
          _ = E (b, t) ((m' * m⁻¹) * m) := congrArg (E (b, t)) hM
          _ = _ := hLeftInv (b, t) _ hR m
      have hTest : ψ (q b m'.val) * profile b =
          ψ (leviMap m'.val * k.val) * weight b := by
        unfold q g weight
        rw [fam.splitComponentEquivariant_relativeLeviSlice J hψsplit]
        ring
      have hHeight : H (q b m'.val) ≤ B₁ * H (leviMap m'.val) := by
        have hgb : H (g b) ≤ B₁ := (hB₀ ⟨b, hb, rfl⟩).trans (le_max_left _ _)
        unfold q
        rw [mul_comm B₁]
        exact (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_left hgb (hH₀ _))
      have hEval : ‖T t (q b m'.val)‖ ≤ (C * B₁ ^ e) * H (leviMap m'.val) ^ e := by
        rw [mul_assoc, ← Real.mul_rpow hB₁ (hH₀ _)]
        exact (hT _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH₀ _) hHeight he) hC)
      rw [← hSame]
      show ‖T t (q b m'.val) * conj (ψ (q b m'.val) * profile b)‖ ≤ _
      rw [hTest, norm_mul, Complex.norm_conj, norm_mul]
      calc
        _ ≤ ((C * B₁ ^ e) * H (leviMap m'.val) ^ e) * (‖ψ (leviMap m'.val * k.val)‖ * D₁) :=
          mul_le_mul hEval (mul_le_mul_of_nonneg_left
            ((hD₀ ⟨b, hb, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)) (mul_nonneg
              (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hB₁ _))
                (Real.rpow_nonneg (hH₀ _) _))
        _ = K₀ * (H (leviMap m'.val) ^ e * ‖ψ (leviMap m'.val * k.val)‖) := by unfold K₀; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmB hK₀
    · have hzero : profile b = 0 := by
        by_contra hn
        exact hb (subset_closure hn)
      simp [indicator_of_notMem hb, E, hzero]
  refine hL.integral_prod_left.congr (Filter.Eventually.of_forall fun z => ?_)
  let f := E z
  have heq : (∫ m, f m ∂(νM)) =
      fam.leviPairing J (T z.2) (g z.1) (fun m => ψ (q z.1 m) * profile z.1) := by
    rw [← integral_discreteQuotientMeasure_out ΓM (isDiscrete_rationalNormOneSubgroup F M)
      Measure.haar f (hE z) (hLeftInv z)]
    rfl
  change (∫ m, conj (coeff z.2 * f m) ∂(νM)) = _
  rw [integral_conj, integral_const_mul, heq]

end Langlands.Global.StandardParabolicFamily
