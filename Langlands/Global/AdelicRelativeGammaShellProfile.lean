import Langlands.Global.AdelicLeviTranslateDifferencePolyExp
import Langlands.Global.AdelicRelativeCutoffLowerLeviHeight
import Langlands.Global.AdelicRelativeGammaSplitProfile

/-! # The fixed-displacement quotient integral in split profiles -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces ArthurRelative

private theorem integrable_splitDensity_pullback {Y A E : Type*}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace E]
    (dy : Measure Y) [SFinite dy] (da : Measure A) [SFinite da] (dx : Measure E) [SFinite dx]
    (chart : E ≃ᵐ A) {c : ℝ≥0} (hc : 0 < c) (hchart : MeasurePreserving chart (c • dx) da)
    {δ : A → ℝ≥0∞} (hδ : Measurable δ) (hfδ : ∀ a, δ a ≠ ⊤)
    {f : Y × A → ℂ} (hint : Integrable f (dy.prod (da.withDensity δ))) :
    let F (z : Y × E) := ((δ (chart z.2)).toReal : ℂ) * f (z.1, chart z.2)
    Integrable F (dy.prod dx) ∧
      (∫ z, f z ∂(dy.prod (da.withDensity δ))) = (c : ℂ) * ∫ z, F z ∂(dy.prod dx) := by
  intro F
  let e := (MeasurableEquiv.refl Y).prodCongr chart
  let δ' (z : Y × E) := δ (chart z.2)
  have hδ' : Measurable δ' := hδ.comp (chart.measurable.comp measurable_snd)
  have hh : MeasurePreserving e (dy.prod ((c • dx).withDensity (δ ∘ chart)))
      (dy.prod (da.withDensity δ)) :=
    (MeasurePreserving.id dy).prod (StandardParabolicFamily.measurePreserving_withDensity_comp hchart hδ)
  have hfun : (fun z => (δ' z).toReal • (f ∘ e) z) = F := by
    funext z
    change (δ (chart z.2)).toReal • f (z.1, chart z.2) = _
    exact Complex.real_smul
  have hf := (hh.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [prod_withDensity_right (hδ.comp chart.measurable)] at hf
  have hscaled : Integrable F (c • (dy.prod dx)) := by
    rw [← Measure.prod_smul_right]
    have h := (integrable_withDensity_iff_integrable_smul' hδ'
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (hfδ (chart z.2)))).mp hf
    rwa [hfun] at h
  refine ⟨?_, ?_⟩
  · exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hscaled
  · rw [← hh.integral_comp' f, prod_withDensity_right (hδ.comp chart.measurable)]
    change (∫ z, (f ∘ e) z ∂(dy.prod (c • dx)).withDensity δ') = _
    rw [integral_withDensity_eq_integral_toReal_smul hδ'
        (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (hfδ (chart z.2))),
      hfun, Measure.prod_smul_right, integral_smul_nnreal_measure]
    simp [NNReal.smul_def, Complex.real_smul, F]

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" R "]" => (Fam).intrinsicStandardFamily Q[R]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "FM[" P "," R "," h "]" => (low[P]).M L[P,R,h]
local notation "pM[" P "," R "," h "]" => (low[P]).p L[P,R,h]
local notation "lM[" P "," R "," h "]" => (low[P]).l L[P,R,h]
local notation "uM[" P "," R "," h "]" => (low[P]).iU L[P,R,h]
local notation "aM[" P "," R "," h "]" => (low[P]).a L[P,R,h]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "H₀" => height hi hK hρ
local notation "KM[" P "]" => (Fam).projectedLeviCompact Q[P] K
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup pM[P,R,h]
local notation "μR[" P "," R "," h "]" =>
  LeftCosetSpace.haarQuotientMeasure Γ[P,R,h] (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,h])
local notation "B[" P "," R "," h "]" =>
  PositiveRealTorus.relativePositiveSubgroup (lM[P,R,h] ≫ pM[P,R,h]) aM[P,R,h]
local notation "Y[" P "," R "," h "]" => normOneSubgroup F FM[P,R,h] × KM[P]
local notation "Inv[" R "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[R]) ((Fam).iU Q[R]) ((Fam).l Q[R])) f

/-- The lower norm-one Haar measure on a rational fundamental domain. -/
def relativeGammaShellLeviMeasure {R P : Finset Roots} (hle : Q[R] ≤ Q[P]) :
    Measure (normOneSubgroup F FM[P,R,hle]) :=
  (Measure.haar : Measure (normOneSubgroup F FM[P,R,hle])).restrict
    (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F FM[P,R,hle])
      (isDiscrete_rationalNormOneSubgroup F FM[P,R,hle]))

/-- The projected compact Haar probability in the relative shell. -/
def relativeGammaShellCompactMeasure (P : Finset Roots) : Measure KM[P] :=
  compactHaarProbability F (M[P]) KM[P] ((Fam).projectedLevi_isIwasawaCompact Q[P] hK).isCompact

/-- The two remaining factors after radical averaging and splitting off
relative coroot coordinates. -/
def relativeGammaShellBaseMeasure {R P : Finset Roots} (hle : Q[R] ≤ Q[P]) : Measure Y[P,R,hle] :=
  (relativeGammaShellLeviMeasure hG hi hν hle).prod (relativeGammaShellCompactMeasure hG hi hν hK P)

local notation "N[" P "," R "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F (M[P]) (SubgroupFunctor.range (uM[P,R,h] ≫ pM[P,R,h]))
local notation "X[" P "," R "]" => (P \ R : Finset Roots) → ℝ

/-- The normalized radical volume restricted to a rational fundamental domain. -/
def relativeGammaShellRadicalMeasure {R P : Finset Roots} (hle : Q[R] ≤ Q[P]) :
    Measure N[P,R,hle] :=
  (AdelicSubgroupPoints.normalizedHaarMeasure F (M[P])
    (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))).restrict
    (LeftCosetSpace.fundamentalDomain (AdelicSubgroupPoints.rationalSubgroup F (M[P])
      (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle])))
      (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F (M[P])
        (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))))

/-- The relative split coordinates in the projected compact shell. -/
def relativeGammaShellSplitChart {R P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi)
    (hle : Q[R] ≤ Q[P]) : X[P,R] ≃ᵐ B[P,R,hle] :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hP hle)).trans
    ((low[P]).relativeSplitCoordinatesEquiv L[P,R,hle]).symm.toMeasurableEquiv

/-- The split component of a shell point, viewed in the ambient group. -/
def relativeGammaShellSplitPoint {R P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi)
    (hle : Q[R] ≤ Q[P]) (x : X[P,R]) : Points :=
  incl[P] ((low[P]).relativeSplitAdelicPoint L[P,R,hle]
    (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hP hle) x))

/-- The relative modular density in the common split coordinates. -/
def relativeGammaShellSplitDensity {R P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi)
    (hle : Q[R] ≤ Q[P]) (x : X[P,R]) : ℂ :=
  (((low[P]).relativeSplitCoordinateDensity L[P,R,hle]
    (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hP hle) x)).toReal : ℂ)

/-- The base point of the split profile in the remaining shell coordinates. -/
def relativeGammaShellBasePoint {R P : Finset Roots} (hle : Q[R] ≤ Q[P])
    (g : K) (y : Y[P,R,hle]) : Points :=
  incl[P] (map F _ _ (lM[P,R,hle] ≫ pM[P,R,hle]) y.1.val) * (incl[P] y.2.val * g.val)

/-- Average a kernel over the radical coordinate and incorporate the modular
measure factor in the common relative split coordinates. -/
def relativeGammaShellKernelProfile {R P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi)
    (hle : Q[R] ≤ Q[P]) (ker : normOneSubgroup F (M[P]) → ℂ) (z : Y[P,R,hle] × X[P,R]) : ℂ :=
  relativeGammaShellSplitDensity hG hi hν hP hle z.2 *
    ∫ n, ker ((low[P]).shellGroupCoordinates L[P,R,hle]
      ((Fam).projectedLevi_isIwasawaCompact Q[P] hK)
      ((n, (relativeGammaShellSplitChart hG hi hν hP hle z.2, z.1.1)), z.1.2))
      ∂relativeGammaShellRadicalMeasure hG hi hν hle

set_option maxHeartbeats 6500000 in
/-- The projected compact chart transports any integrable quotient kernel to its
radical average. The normalization scalar depends on the measures and chart
and is common to all kernels. -/
theorem relativeGammaShellIntegration {R P : Finset Roots}
    (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi)
    {Ω : Type*} [MeasurableSpace Ω] (dΩ : Measure Ω) [SFinite dΩ] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ker : Ω → normOneSubgroup F (M[P]) → ℂ),
      (∀ ξ (r : Γ[P,R,hle]) (w : normOneSubgroup F (M[P])), ker ξ (r.val * w) = ker ξ w) →
      Integrable (fun p : Ω × LeftCosetSpace Γ[P,R,hle] => ker p.1 p.2.out) (dΩ.prod μR[P,R,hle]) →
      let dy := dΩ.prod (relativeGammaShellBaseMeasure hG hi hν hK hle)
      let profile (p : (Ω × Y[P,R,hle]) × X[P,R]) :=
        relativeGammaShellKernelProfile hG hi hν hK hP hle (ker p.1.1) (p.1.2, p.2)
      Integrable profile (dy.prod volume) ∧
        (∫ p : Ω × LeftCosetSpace Γ[P,R,hle], ker p.1 p.2.out ∂(dΩ.prod μR[P,R,hle])) =
          (c : ℂ) * ∫ z, profile z ∂(dy.prod volume) := by
  have : IsAffineHom (M[P]).X.hom := ((Fam).isCompatible Q[P]).levi.isConnectedReductive.isAffineHom
  let K' := KM[P]
  let hKI : IsIwasawaCompact ((low[P]).p (low[P]).bot) K' :=
    (Fam).projectedLevi_isIwasawaCompact Q[P] hK
  obtain ⟨da, -, hsf, c, hc, hchart, -, hshell⟩ :=
    (low[P]).relativeCorootIwasawaMeasure L[P,R,hle] hKI
  let : SigmaFinite da := hsf
  let N := N[P,R,hle]
  let A := B[P,R,hle]
  let M₁ := normOneSubgroup F FM[P,R,hle]
  let Xco := X[P,R]
  have hNc := AdelicSubgroupPoints.isClosed_adelicPoints_range F (M[P]) (uM[P,R,hle] ≫ pM[P,R,hle])
  have : LocallyCompactSpace N := hNc.locallyCompactSpace
  have : IsClosed (N : Set (AdelicGroupPoints F (M[P]))) := hNc
  let : SigmaCompactSpace N := hNc.sigmaCompactSpace
  have hM₁c := isClosed_normOneSubgroup F FM[P,R,hle]
  let : LocallyCompactSpace M₁ := hM₁c.locallyCompactSpace
  let : SigmaCompactSpace M₁ := hM₁c.sigmaCompactSpace
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F (M[P])
      (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))) :=
    (low[P]).compactSpace_radicalRationalQuotient L[P,R,hle]
  let dn₀ := AdelicSubgroupPoints.normalizedHaarMeasure F (M[P])
      (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))
  have : dn₀.IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure _
  let dn := relativeGammaShellRadicalMeasure hG hi hν hle
  let dm := relativeGammaShellLeviMeasure hG hi hν hle
  let dk := relativeGammaShellCompactMeasure hG hi hν hK P
  let : SFinite dn := by
    change SFinite (dn₀.restrict _)
    infer_instance
  let : SFinite dm := by
    change SFinite ((Measure.haar : Measure M₁).restrict _)
    infer_instance
  let : IsProbabilityMeasure dk := compactHaarProbability_isProbabilityMeasure F (M[P]) K' hKI.isCompact
  let δ := ParabolicIwasawaMeasure.relativePositiveDensity pM[P,R,hle] lM[P,R,hle] aM[P,R,hle]
  let db := da.withDensity δ
  have hδ : Measurable δ :=
    ENNReal.measurable_ofReal.comp ((ParabolicIwasawaMeasure.continuous_inverseModulus lM[P,R,hle]).measurable.comp
      ((PositiveRealTorus.positivePointMap F FM[P,R,hle] ((low[P]).A L[P,R,hle])
        aM[P,R,hle]).continuous.measurable.comp measurable_subtype_coe))
  have hfδ (b : A) : δ b ≠ ⊤ := ENNReal.ofReal_ne_top
  let index := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hP hle)
  let chart := relativeGammaShellSplitChart hG hi hν hP hle
  have hindex : MeasurePreserving index (volume : Measure Xco) volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) _
  have hindexc : MeasurePreserving index (c • (volume : Measure Xco)) (c • volume) :=
    ⟨hindex.measurable, by rw [Measure.map_smul _ hindex.measurable.aemeasurable, hindex.map_eq]⟩
  have hchart' : MeasurePreserving chart (c • (volume : Measure Xco)) da := hchart.comp hindexc
  refine ⟨c, hc, ?_⟩
  intro ker hkinv hint dy profile
  let : SFinite dy := by
    change SFinite (dΩ.prod (dm.prod dk))
    infer_instance
  let q := (low[P]).characteristicShellCoordinates L[P,R,hle] hKI
  let dnmk := (low[P]).shellGroupCoordinates L[P,R,hle] hKI
  let src : Measure ((N × (A × M₁)) × K') := (dn.prod (db.prod dm)).prod dk
  let : SFinite src := inferInstanceAs (SFinite ((dn.prod (db.prod dm)).prod dk))
  let e₀ := (MeasurableEquiv.refl Ω).prodCongr
    (StandardParabolicFamily.shellReorder (N := N) (B := A) (M := M₁) (K := K'))
  let e₁ : (Ω × (M₁ × K')) × (A × N) ≃ᵐ Ω × (M₁ × K') × (A × N) :=
    MeasurableEquiv.prodAssoc
  let e₂ : ((Ω × (M₁ × K')) × A) × N ≃ᵐ (Ω × (M₁ × K')) × (A × N) :=
    MeasurableEquiv.prodAssoc
  have hreorder : MeasurePreserving e₀ (dΩ.prod src)
      (dΩ.prod ((dm.prod dk).prod (db.prod dn))) :=
    (MeasurePreserving.id dΩ).prod (StandardParabolicFamily.measurePreserving_shellReorder dn db dm dk)
  have he₁ : MeasurePreserving e₁ (dy.prod (db.prod dn))
      (dΩ.prod ((dm.prod dk).prod (db.prod dn))) := measurePreserving_prodAssoc dΩ (dm.prod dk) (db.prod dn)
  have he₂ : MeasurePreserving e₂ ((dy.prod db).prod dn) (dy.prod (db.prod dn)) :=
    measurePreserving_prodAssoc dy db dn
  let e := e₂.trans (e₁.trans e₀.symm)
  have he : MeasurePreserving e ((dy.prod db).prod dn) (dΩ.prod src) :=
    (hreorder.symm e₀).comp (he₁.comp he₂)
  have hm : MeasurePreserving (Prod.map (id : Ω → Ω) q) (dΩ.prod src) (dΩ.prod μR[P,R,hle]) :=
    (MeasurePreserving.id dΩ).prod hshell
  let kerQ (p : Ω × LeftCosetSpace Γ[P,R,hle]) := ker p.1 p.2.out
  let shell (z : ((Ω × (M₁ × K')) × A) × N) :=
    ker z.1.1.1 (dnmk ((z.2, (z.1.2, z.1.1.2.1)), z.1.1.2.2))
  have hs : ∀ z, kerQ (Prod.map (id : Ω → Ω) q (e z)) = shell z := by
    intro z
    change ker z.1.1.1 (LeftCosetSpace.mk Γ[P,R,hle] _).out = _
    exact LeftCosetSpace.out_mk_of_invariant _ _ (fun r hr => hkinv z.1.1.1 ⟨r, hr⟩) _
  have hprod : Integrable shell ((dy.prod db).prod dn) :=
    ((hm.comp he).integrable_comp_of_integrable hint).congr (ae_of_all _ hs)
  have hprodInt : (∫ p, kerQ p ∂(dΩ.prod μR[P,R,hle])) = ∫ z, shell z ∂((dy.prod db).prod dn) := by
    have h := hm.comp he
    rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hint.aestronglyMeasurable)).trans
      (integral_congr_ae (ae_of_all _ hs))
  let raw (z : (Ω × (M₁ × K')) × A) := ∫ nn, shell (z, nn) ∂dn
  have hraw : Integrable raw (dy.prod db) := hprod.integral_prod_left
  have hPull : ∀ z, ((δ (chart z.2)).toReal : ℂ) * raw (z.1, chart z.2) = profile z := fun _ => rfl
  obtain ⟨hF, hFint⟩ := integrable_splitDensity_pullback dy da volume chart hc hchart' hδ hfδ hraw
  refine ⟨hF.congr (ae_of_all _ hPull), hprodInt.trans ?_⟩
  rw [integral_prod _ hprod]
  change (∫ z, raw z ∂(dy.prod db)) = _
  rw [hFint]
  exact congrArg (((c : ℂ) * ·)) (integral_congr_ae (ae_of_all _ hPull))

set_option maxHeartbeats 2900000 in
/-- The fixed-displacement single-truncation kernel has shell profile equal to
its averaged split density times the relative cutoff. -/
theorem relativeGammaShellKernelProfile_one {R P : Finset Roots}
    (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) (Tp X : V T)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hφ : Inv[P,φ]) (hψc : Continuous ψ) (hψ : Inv[P,ψ])
    (g : K) (z : Y[P,R,hle] × X[P,R]) :
    let hPs : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
    relativeGammaShellKernelProfile hG hi hν hK hP hle
      (relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ g 1 X) z =
      relativeGammaSplitProfile hG hi hν D hK hρ hP hle Tp φ ψ
        (relativeGammaShellBasePoint hG hi hν hle g z.1) z.2 *
      (gammaPrime hG hi ν D R P (splitCoordinateVector hG hi ν D R P hPs z.2 - Tp) X : ℂ) := by
  intro hPs
  have : IsAffineHom (M[P]).X.hom := ((Fam).isCompatible Q[P]).levi.isConnectedReductive.isAffineHom
  let hKI := (Fam).projectedLevi_isIwasawaCompact Q[P] hK
  let b := relativeGammaShellSplitChart hG hi hν hP hle z.2
  let w := relativeGammaShellSplitPoint hG hi hν hP hle z.2
  let y := relativeGammaShellBasePoint hG hi hν hle g z.1
  let d := relativeGammaShellSplitDensity hG hi hν hP hle z.2
  have hy : H₀ y ∈ corootSubspace D (R : Set Roots) :=
    relativeCutoffLowerLeviHeight hG hi hν D hK hρ R P (hRP.trans hP) hle z.1.1 z.1.2 g
  obtain ⟨a, _, hp, _, hHa, _⟩ := relativeSplitPoint_spec hG hi hν D hK hρ hP hRP hle hPs z.2
  have hheight : H₀ (w * y) = splitCoordinateVector hG hi ν D R P hPs z.2 + H₀ y := by
    change H₀ (incl[P] ((low[P]).relativeSplitAdelicPoint L[P,R,hle] _) * y) = _
    rw [hp, hHa]
  have hz : splitCoordinateVector hG hi ν D R P hPs z.2 + H₀ y - Tp =
      (splitCoordinateVector hG hi ν D R P hPs z.2 - Tp) + H₀ y := by abel
  have hcut := (relativeCutoffs_add_lowerCorootSubspace hG hi hν D hRP hPs hy
    (splitCoordinateVector hG hi ν D R P hPs z.2 - Tp) X).2.1
  have hR := integral_shellRadical_gammaTerm hG hi hν D hK hρ hP hRP hle Tp X
    hφc hφ hψc hψ g.val hKI b z.1.1 z.1.2
  change d * (∫ n, relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ g 1 X
      ((low[P]).shellGroupCoordinates L[P,R,hle] hKI ((n, (b, z.1.1)), z.1.2))
      ∂relativeGammaShellRadicalMeasure hG hi hν hle) =
    (d * (relativeTruncation hG hi D hK hρ R Tp φ (w * y) *
      (starRingEnd ℂ) ((Fam).constantTerm Q[R] ψ (w * y)))) * _
  simp only [relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ]
  rw [show (∫ n, _ ∂relativeGammaShellRadicalMeasure hG hi hν hle) = _ from hR]
  change d * (relativeTruncation hG hi D hK hρ R Tp φ (w * y) *
    (gammaPrime hG hi ν D R P (H₀ (w * y) - Tp) X : ℂ) *
    (starRingEnd ℂ) ((Fam).constantTerm Q[R] ψ (w * y))) = _
  rw [hheight, hz, hcut]
  ring

end Langlands.Global.ArthurTruncation
