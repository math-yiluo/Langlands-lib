import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannProof
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFactorization
import Langlands.Covering.KazhdanPatterson.KPSectionInductionComparison
import Langlands.Covering.KazhdanPatterson.KPSectionWeylAverage
import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionMajorant
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann
import Langlands.Covering.KazhdanPatterson.KPTorusTameCentralizer
import Langlands.Global.AdeleQuotientCompactProof

/-! # The Kazhdan–Patterson realization of Eisenstein sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

section KP

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "G" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "T₀" => kpAdelicTorusPreimage D
local notation "hT₀" => kpAdelicTorusPreimage_le_borelPreimage D
local notation "hS₀" => kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ

local instance factorizableSectionsTopology : TopologicalSpace G := D.adelicTopology
local instance factorizableAdeleMeasurableSpace : MeasurableSpace (Adeles K) := borel _
local instance factorizableAdeleBorelSpace : BorelSpace (Adeles K) := ⟨rfl⟩
local instance factorizableAdeleSecondCountable : SecondCountableTopology (Adeles K) :=
  adeles_secondCountableTopology K
local instance factorizableAdeleLocallyCompact : LocallyCompactSpace (Adeles K) :=
  adeles_locallyCompactSpace K

variable {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ}

private theorem kpEisensteinSections_eq_borelInducedFunctions
    (ω₀ : S₀ →* ℂˣ) (hω₀ : IsKPRationalExtension D c σ ω ω₀) :
    kpEisensteinSections D c σ hOpen hπ hA hσ ω =
      borelInducedFunctions π U S₀ (le_trans hS₀ hT₀) ω₀ := by
  ext f
  constructor
  · intro hf
    exact ⟨hf.1.1, hf.1.2.1, hf.1.2.2.1,
      kpEisensteinSections_mul_of_mem_rational D c σ hσ hOpen hπ hA ω ω₀ hω₀ hf,
      hf.1.2.2.2.2⟩
  · intro hf
    refine ⟨⟨hf.1, hf.2.1, hf.2.2.1, fun m e => ?_, hf.2.2.2.2⟩, fun t e => ?_⟩
    · have h := hf.2.2.2.1 ⟨m, Subgroup.mem_sup_right m.2⟩ e
      rw [hω₀.1 m] at h
      exact h
    · let m : S₀ := ⟨σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t),
        Subgroup.mem_sup_left ⟨t, rfl⟩⟩
      have h := hf.2.2.2.1 m e
      rw [hω₀.2 t m rfl, borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _),
        Units.val_one, one_mul, one_mul] at h
      exact h

variable {H : ∀ v, Subgroup (D.localCocycle v).Extension}
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  {hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H}
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

local notation "Hs" => kpAdelicLocalProduct D H
local notation "Q" => kpStarQuotient D c σ H
local notation "borelLe" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)

local instance factorizableQuotientMeasurableSpace (H₁ : Subgroup G) :
    MeasurableSpace (H₁ ⧸ Subgroup.subgroupOf S₀ H₁) := borel _

local instance factorizableQuotientBorelSpace (H₁ : Subgroup G) :
    BorelSpace (H₁ ⧸ Subgroup.subgroupOf S₀ H₁) := ⟨rfl⟩

set_option maxHeartbeats 1500000 in
private theorem exists_kpSectionAverage_linearEquiv_of_torus [IsTopologicalGroup G]
    (μ : Measure Q) (ω₀ : S₀ →* ℂˣ) (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    (e : kpTorusInducedFunctions π T₀ S₀ hS₀ ω₀ ≃ₗ[ℂ] kpTorusInducedFunctions π T₀ Hs hT ω')
    (he : ∀ f, (e f).val = kpTorusAverage T₀ Hs S₀ hT ω' μ f)
    (heq : ∀ t f, e (kpTorusInducedRepresentation π T₀ S₀ hS₀ ω₀ t f) =
      kpTorusInducedRepresentation π T₀ Hs hT ω' t (e f))
    (hfinite : ∀ V ∈ 𝓝 (1 : T₀), FiniteDimensional ℂ
      (kpTorusRightInvariantSubmodule π T₀ (kpTorusInducedFunctions π T₀ Hs hT ω') V)) :
    ∃ e' : kpEisensteinSections D c σ hOpen hπ hA hσ ω ≃ₗ[ℂ]
        borelInducedFunctions π U Hs borelLe ω',
      ∀ f, (e' f).val = kpSectionAverage π Hs S₀ borelLe ω' μ f := by
  have hp := (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous
  have hU (t : T₀) {a b : ℕ} (hab : a + b = r) (y : AdelicBlockUnipotent K a b) :
      ∃ y', (t : G) * (U).lift hab y * (t : G)⁻¹ = (U).lift hab y' := by
    obtain ⟨d, hd⟩ := t.2
    refine ⟨blockDiagonalConj hab d y, ?_⟩
    exact UnipotentLiftFamily.mul_lift_mul_inv U
      (fun z hz x => kpNumberFieldAdelicProjection_ker_commute D z hz x)
      (NeZero.pos n) (kpNumberFieldAdelicProjection_ker_pow D hA) hab hd.symm y
  obtain ⟨e', he'⟩ := exists_kpSectionTorusMap_linearEquiv
    (hp := hp) (hTT := le_rfl) (hT := hT₀) e heq hU hfinite
  let j := LinearEquiv.ofEq _ _ (kpEisensteinSections_eq_borelInducedFunctions
    D c hOpen hπ hA σ hσ ω₀ hω₀)
  refine ⟨j.trans e', fun f => ?_⟩
  funext g
  let f₀ := kpBorelInducedTorusSlice U hp T₀ le_rfl hT₀ S₀ hS₀ ω₀ g (j f)
  change (e' (j f)).val g = _
  calc
    _ = (e f₀).val 1 := congrFun (he' (j f)) g
    _ = kpTorusAverage T₀ Hs S₀ hT ω' μ (kpSectionTorusSlice π T₀ hT₀ f g) 1 :=
      congrFun (he f₀) 1
    _ = _ := (kpSectionAverage_eq_kpTorusAverage π T₀ Hs S₀ hT₀ hT ω' μ f g).symm

set_option maxHeartbeats 1500000 in
private theorem kpSectionAverage_intertwining_of_measure_independence
    (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hH : IsKPLocalMaximalAbelianFamily D H) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    [CompactSpace Q] (μ : Measure Q) {f : G → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (havg : ∀ μ₀ : Measure Q, IsProbabilityMeasure μ₀ → SMulInvariantMeasure Hs Q μ₀ →
      kpSectionAverage π Hs S₀ borelLe ω' μ f = kpSectionAverage π Hs S₀ borelLe ω' μ₀ f)
    {l : Fin r → ℝ} (hexp : IsKPEisensteinExponent D c ω l) (hdom : IsKPEisensteinDominant l)
    (μA : Measure (Adeles K)) (hμA : IsCovolumeOneAdeleHaar μA)
    (w : Equiv.Perm (Fin r)) (H' : Subgroup G)
    (hH' : H' = Subgroup.map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom Hs)
    (hT' : H' ≤ kpAdelicTorusPreimage D) (ω'' : H' →* ℂˣ)
    (hω'' : ∀ (h : Hs) (h' : H'), (h' : G) =
      σ (GroupScheme.GeneralLinear.permGL K w) * h *
        (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ω'' h' = ω' h)
    (μ' : Measure (H' ⧸ Subgroup.subgroupOf S₀ H'))
    (hμ' : IsProbabilityMeasure μ')
    (hμ'inv : SMulInvariantMeasure H' (H' ⧸ Subgroup.subgroupOf S₀ H') μ') (g : G) :
    borelIntertwiningIntegral U μA w (kpSectionAverage π Hs S₀ borelLe ω' μ f) g =
      kpSectionAverage π H' S₀ (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω'' μ'
        (borelIntertwiningIntegral U μA w f) g := by
  subst H'
  let := D.adelic_isTopologicalGroup hOpen
  let := compactSpace_adeleQuotient K
  let := hμA.1
  let a := σ (GroupScheme.GeneralLinear.permGL K w)
  let d := kpSectionWeylQuotient D c σ hσ w Hs
  let μ₀ : Measure Q := μ'.map d.symm
  have hμ₀prob : IsProbabilityMeasure μ₀ := by
    constructor
    calc
      μ₀ Set.univ = μ' (d.symm ⁻¹' Set.univ) :=
        Measure.map_apply (μ := μ') d.symm.measurable MeasurableSet.univ
      _ = 1 := hμ'.measure_univ
  have hμ₀ : SMulInvariantMeasure Hs Q μ₀ :=
    @smulInvariantMeasure_map_kpSectionConjugateQuotient_symm _ _ _ _ Hs S₀ a
      (conj_mem_kpRationalPowerCenterSubgroup_weyl_iff D c σ hσ w) μ' hμ'inv
  have : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀prob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hcent : (π).ker ≤ Subgroup.center G := by
    intro z hz
    exact Subgroup.mem_center_iff.mpr fun x =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz x).symm
  have hpow : ∀ z ∈ (π).ker, z ^ n = 1 := kpNumberFieldAdelicProjection_ker_pow D hA
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow (NeZero.pos n) hsurj
  have hL : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U (NeZero.pos n) hcent hpow hsurj
  have hLc := continuous_borelUnipotentSplitting (NeZero.pos n) hcent hpow hsurj hp
  have hcomm := kpAdelicLocalProduct_mul_comm D H hH.2.1
  have hleft := kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω
    Hs hc borelLe ω' hω' hf
  have hfactor := continuous_kpSectionFactor (p := π) (H := Hs) (hB := borelLe) hω'.1
    (continuous_borelHalfModulus_of_le_borelTorusPreimage hp.continuous hT borelLe)
  obtain ⟨M, _, hM⟩ := kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
    hω hexp hf
  have hint := integrable_kpSectionIntertwiningIntegrand U w hp.continuous hcomm hleft
    hf.1.1 hfactor L.val hL hLc L.property l hdom hM μ₀ μA hμA g
  rw [havg μ₀ hμ₀prob hμ₀]
  have hfinite : IsFiniteMeasure μ' := ⟨by
    rw [hμ'.measure_univ]
    exact ENNReal.one_lt_top⟩
  exact @borelIntertwiningIntegral_kpSectionAverage_weyl K _ _ n _ r A _ D c σ hσ _ _
    w Hs U hcent hpow L.val hL μA inferInstance hμA.1 hcomm borelLe hT' ω' ω''
    (fun h => hω'' h _ rfl) μ' hfinite f hleft g hint

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem kpLocalTorus_separates_of_centralizer_decomposition
    (hH : IsKPLocalMaximalAbelianFamily D H) (v : KTheory.NumberFieldPlace K)
    (hlevel : D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v)
    (Z : Subgroup (D.localCocycle v).Extension) (hZ : Z ≤ kpLocalTorusPreimage D v)
    (hZcomm : ∀ z ∈ Z, ∀ y ∈ kpLocalTorusPreimage D v, Commute z y)
    (hdecomp : ∀ x ∈ kpLocalTorusPreimage D v,
      (∀ y ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, Commute x y) →
      ∃ z ∈ Z, ∃ k ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, x = z * k)
    (x : (D.localCocycle v).Extension) (hx : x ∈ kpLocalTorusPreimage D v) (hxH : x ∉ H v) :
    ∃ k ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, ¬ Commute k x := by
  by_contra! hcomm
  obtain ⟨z, hz, k, hk, rfl⟩ := hdecomp x hx (fun y hy => (hcomm y hy).symm)
  exact hxH ((H v).mul_mem
    (mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH (hZ hz)
      (fun y hy => (hZcomm z hz y (hH.1 v hy)).symm))
    (hlevel hk))

section LocalDiagonal

variable (v : KTheory.NumberFieldPlace K)

local notation "Δ" => GroupScheme.GeneralLinear.diagonalMatrixUnits (KTheory.placeCompletion K v)
local notation "Eᵥ" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "Tᵥ" => kpLocalTorusPreimage D v
local notation "Pᵥ" => (torusScalarPowerSubgroup c n r :
  Subgroup (Fin r → (KTheory.placeCompletion K v)ˣ))
local notation "Zᵥ" => Subgroup.comap (projection (D.localCocycle v)) (Subgroup.map Δ Pᵥ)

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem kpLocalTorus_separates_of_scalarPower
    (hH : IsKPLocalMaximalAbelianFamily D H)
    (hlevel : D.liftedLevel v ⊓ Tᵥ ≤ H v)
    (η : (KTheory.placeCompletion K v)ˣ →* (KTheory.placeCompletion K v)ˣ →* A)
    (hrad : Pᵥ ≤ torusRadical η c)
    (hdiag : ∀ {z y : Eᵥ} {t u : Fin r → (KTheory.placeCompletion K v)ˣ},
      z.right = diagonalUnits t → y.right = diagonalUnits u →
        (Commute z y ↔ torusCommutatorPairing η c t u = 1))
    (hdecomp : ∀ x ∈ Tᵥ,
      (∀ y ∈ D.liftedLevel v ⊓ Tᵥ, Commute x y) →
        ∃ z ∈ Zᵥ, ∃ k ∈ D.liftedLevel v ⊓ Tᵥ, x = z * k) :
    ∀ x ∈ Tᵥ, x ∉ H v → ∃ k ∈ D.liftedLevel v ⊓ Tᵥ, ¬ Commute k x := by
  apply kpLocalTorus_separates_of_centralizer_decomposition D hH v hlevel Zᵥ _ _ hdecomp
  · rintro z ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro z ⟨t, ht, hzt⟩ y ⟨u, hyu⟩
    have hzt' : z.right = diagonalUnits t := hzt.symm.trans (Units.ext rfl)
    have hyu' : y.right = diagonalUnits u := hyu.symm.trans (Units.ext rfl)
    exact (hdiag hzt' hyu').mpr ((mem_torusRadical_iff η c t).mp (hrad ht) u)

end LocalDiagonal

set_option maxHeartbeats 2400000 in
private theorem kpFactorizableSectionsProperties_of_torus [IsTopologicalGroup G]
    (ε : A →* ℂˣ) (hε : Function.Injective ε)
    (hSvN : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε)
    (hdatum : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
      ∀ (ω₀ : S₀ →* ℂˣ), IsKPRationalExtension D c σ ω ω₀ →
      ∀ (H : ∀ v, Subgroup (D.localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D H →
      ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
        (_hT : kpAdelicLocalProduct D H ≤ T₀) (ω' : kpAdelicLocalProduct D H →* ℂˣ),
        IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
        IsKPTorusStoneVonNeumannDatum π T₀ S₀ (kpAdelicLocalProduct D H)
          (kpPowerCenterPreimage D c) (kpCoefficientSubgroup D) ω₀ ω')
    (hsep : ∀ (H : ∀ v, Subgroup (D.localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D H →
      ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
        D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v →
        ∀ m ∈ kpLocalTorusPreimage D v, m ∉ H v →
          ∃ k ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, ¬ Commute k m) :
    KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε := by
  intro ω hω H hH hc hT ω' hω' μ hμ hμinv
  let := hμ
  let := hμinv
  obtain ⟨⟨ω₀, hω₀⟩, hstar⟩ := hSvN ω hω
  obtain ⟨hcompact, _, he⟩ := hstar ω₀ hω₀ H hH hc hT ω' hω'
  let := hcompact
  obtain ⟨_, e, he, heq, _, _⟩ := he μ hμ hμinv
  have d := hdatum ω hω ω₀ hω₀ H hH hc hT ω' hω'
  let H₀ := kpAdelicLocalProduct D H
  have hfinite (V : Set T₀) (hV : V ∈ 𝓝 (1 : T₀)) :
      FiniteDimensional ℂ (kpTorusRightInvariantSubmodule π T₀
        (kpTorusInducedFunctions π T₀ H₀ hT ω') V) := by
    obtain ⟨F, hF⟩ := d.exists_finset_of_rightInvariant V hV
    exact finiteDimensional_kpTorusRightInvariantSubmodule T₀ H₀ hT ω' V F hF
  obtain ⟨e', he'⟩ := exists_kpSectionAverage_linearEquiv_of_torus D c hOpen hπ hA σ hσ
    hT ω' μ ω₀ hω₀ e he heq hfinite
  let W := kpEisensteinSections D c σ hOpen hπ hA hσ ω
  let h₀ := hT.trans hT₀
  let Ψ := kpSectionAverage π H₀ S₀ h₀ ω' μ
  refine ⟨?_, ⟨e', he'⟩, ?_, ?_, ?_, ?_⟩
  · intro f hf g
    exact integrable_kpSectionAverageIntegrand_of_section D c hOpen hπ hA σ hσ
      H hT ω' μ hH hω' hf g
  · exact kpSectionAverage_comp_mul_right π H₀ S₀ h₀ ω' μ
  · intro f hf x
    refine ⟨fun h g => kpSectionAverage_mul_right_of_invariant D c σ H hT ω' μ x h g, ?_⟩
    intro h g
    let f₀ : W := ⟨f, hf⟩
    let f₁ : W := ⟨fun z => f (z * x), kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf x⟩
    have h' : e' f₁ = e' f₀ := by
      apply Subtype.ext
      rw [he' f₁, he' f₀]
      funext y
      change Ψ (fun z => f (z * x)) y = Ψ f y
      exact (kpSectionAverage_comp_mul_right π H₀ S₀ h₀ ω' μ f x y).trans (h y)
    exact congrFun (congrArg Subtype.val (e'.injective h')) g
  · intro l hl hdom μA hμA w H' hH' hT' ω'' hω'' μ' hμ' hμ'inv f hf g
    refine kpSectionAverage_intertwining_of_measure_independence D c hOpen hπ hA σ hσ hT ω'
      hω hH hω' μ hf ?_ hl hdom μA hμA w H' hH' hT' ω'' hω'' μ' hμ' hμ'inv g
    intro μ₀ hμ₀ hμ₀inv
    let := hμ₀
    let := hμ₀inv
    let : BorelSpace (kpStarQuotient D c σ H) := ⟨rfl⟩
    funext z
    let j := LinearEquiv.ofEq _ _ (kpEisensteinSections_eq_borelInducedFunctions
      D c hOpen hπ hA σ hσ ω₀ hω₀)
    let f₀ := kpBorelInducedTorusSlice U
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous
      T₀ le_rfl hT₀ S₀ hS₀ ω₀ z (j ⟨f, hf⟩)
    calc
      _ = kpTorusAverage T₀ H₀ S₀ hT ω' μ f₀ 1 :=
        kpSectionAverage_eq_kpTorusAverage π T₀ H₀ S₀ hT₀ hT ω' μ f z
      _ = kpTorusAverage T₀ H₀ S₀ hT ω' μ₀ f₀ 1 :=
        congrFun (d.average_eq_average μ μ₀ f₀.property) 1
      _ = _ := (kpSectionAverage_eq_kpTorusAverage π T₀ H₀ S₀ hT₀ hT ω' μ₀ f z).symm
  · intro B hB f hf hright
    exact exists_kpSectionAverageFactorization D c hOpen hπ hA σ hσ ε H hT ω' μ
      hH hω hω' hε hf B (fun v hv => (hB v hv).1) (fun v hv => (hB v hv).2.2.1)
      (fun v hv => (hB v hv).2.2.2)
      (fun v hv => hsep H hH v (hB v hv).1 (hB v hv).2.2.1) hright

end KP

section Tame

open KTheory GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
private theorem kpNumberFieldTameTorus_separates
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlevel : (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v) :
    ∀ x ∈ kpLocalTorusPreimage D₀ v, x ∉ H v →
      ∃ k ∈ (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v, ¬ Commute k x := by
  rcases v with v | v
  · let η := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)
    have hskew (a b : (placeCompletion K (.inl v))ˣ) : η b a = (η a b)⁻¹ := by
      simpa only [η, WeilHilbertSymbol.kpNumberFieldPlacePairing_apply] using
        (SteinbergSymbol.swap (placeSteinbergSymbol hζ (.inl v)) b a)
    have hpow (a : rootsOfUnity n K) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    apply kpLocalTorus_separates_of_scalarPower D₀ c (.inl v) hH hlevel η
    · exact torusScalarPowerSubgroup_le_torusRadical η hskew c n hpow
    · exact WeilHilbertSymbol.kpNumberFieldLocalDiagonal_commute_iff hζ c hc ρ hJ s hs hcoeff (.inl v)
    · intro x hx hcomm
      exact WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs
        hcoeff v hv hx hcomm
  · exact False.elim hv

end Tame

section Realization

open KTheory GlobalClassFieldTheory.Reciprocity
open scoped commutatorElement

/-- The realization of `𝓕₀(ω)` through `H̃_{*,𝔸}` (Kazhdan–Patterson, pp. 107–109) for the
number field cover built from the Weil Hilbert symbol. -/
theorem kpFactorizableSectionsStatement_holds : KPFactorizableSectionsStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  change KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε
  let : TopologicalSpace D.cocycle.Extension := D.adelicTopology
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  have hSvN : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε :=
    kpAdelicStoneVonNeumann.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  let T := kpAdelicTorusPreimage D
  let S := kpRationalPowerCenterSubgroup D c σ
  let P := kpPowerCenterPreimage D c
  let Z := kpCoefficientSubgroup D
  have hSmax : T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) = S :=
    kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ s hs hcoeff hTor
  have hSle : S ≤ T := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
  have hPS : P ≤ S := le_sup_right
  have hZP : Z ≤ P := kpCoefficientSubgroup_le_kpPowerCenterPreimage D c
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  have hPcent (a : D.cocycle.Extension) (ha : a ∈ P) (b : D.cocycle.Extension) (hb : b ∈ T) :
      a * b = b * a := by
    refine kpPowerCenterPreimage_central D c (ideleHilbertPairing hζ)⁻¹ hskew hA ?_ ha hb
    intro x y t w hx hy
    exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy
  have hdecomp := WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes
    hζ c hc ρ hJ s hs hcoeff
  refine kpFactorizableSectionsProperties_of_torus D c hOpen hπ hA σ hσ ε hε hSvN ?_ ?_
  · intro ω hω ω₀ hω₀ H hH hc' hT ω' hω'
    let Hs := kpAdelicLocalProduct D H
    have hHmax : T ⊓ Subgroup.centralizer (Hs : Set D.cocycle.Extension) = Hs :=
      kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D H hH
    have hP_local := kpLocalPowerCenterPreimage_le_of_adelic_central D H c hH hPcent
    exact {
      S_le := hSle
      H_le := hT
      H_comm := fun _ ha _ hb => kpAdelicLocalProduct_commute D H hH.2.1 ha hb
      H_max := fun x hx hcom => by
        show x ∈ Hs
        rw [← hHmax]
        exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
      S_comm := fun a ha b hb => by
        have ha' : a ∈ T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) := hSmax.symm ▸ ha
        exact (Subgroup.mem_centralizer_iff.mp ha'.2 b hb).symm
      S_max := fun x hx hcom => by
        show x ∈ S
        rw [← hSmax]
        exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
      Z_le_S := hZP.trans hPS
      Z_le_H := hZP.trans hc'
      Z_finite := kpCoefficientSubgroup_finite D
      Z_central := fun _ hz x _ => kpCoefficientSubgroup_central D hz x
      commutator_mem := fun _ hx _ hy => commutatorElement_mem_kpCoefficientSubgroup D hx hy
      P_le_S := hPS
      P_le_H := hc'
      P_central := hPcent
      agree := kpRationalExtension_eq_kpStarCharacter hσ hPcent hω₀ hω'
      eq_one_of_mem_Z := fun _ hz =>
        kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup hε hω hω' hz
      continuous_χ' := hω'.1
      isOpen_H := isOpen_kpAdelicLocalProduct D H hOpen c hH hπ hP_local
      small := kpAdelicTorus_small D hOpen c hπ
      support := kpAdelicTorus_support D c H hdecomp hH hP_local }
  · intro H hH v hv hlevel
    exact kpNumberFieldTameTorus_separates hζ c hc ρ hJ s hs hcoeff hH v hv hlevel

end Realization

end Langlands.KazhdanPatterson
