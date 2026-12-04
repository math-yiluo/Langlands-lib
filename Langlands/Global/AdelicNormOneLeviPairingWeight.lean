import Langlands.Global.AdelicStandardLeviSplitCentreAction
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicLeviQuotientWeightProportionality

/-! # The split-central weight in the norm-one Levi pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints PositiveRealTorus
  ArthurParabolicSpaces ArthurRelative InducedInnerProductIntegrable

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
local notation "dk" => compactHaarProbability F G K hK.isCompact

set_option quotPrecheck false

local notation "Q[" P "]" => (Fam).finsetIndex P
local notation "M[" P "]" => (Fam).M Q[P]
local notation "P[" Q "]" => (Fam).P Q[Q]
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "pM[" P "," R "," h "]" => (low[P]).p L[P,R,h]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup pM[P,R,h]
local notation "μR[" P "," R "," h "]" => LeftCosetSpace.haarQuotientMeasure Γ[P,R,h]
  (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,h])
local notation "toP[" P "]" => map F (M[P]) (P[P]) ((Fam).l Q[P])
local notation "Inv[" P "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[P]) ((Fam).iU Q[P]) ((Fam).l Q[P])) f

set_option maxHeartbeats 2600000 in
/-- The intrinsic and ambient descriptions give the same rational subgroup
of the norm-one Levi. -/
theorem leviParabolicRationalSubgroup_comap_normOne {R P : Finset Roots}
    (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) :
    (leviParabolicRationalSubgroup i ν (R : Set Roots) Q[P].val).comap
      (normOneSubgroup F M[P]).subtype = Γ[P,R,hle] := by
  ext m
  have hrim := rationalImage_familyParabolic hG hi hν (hRP.trans hP)
  constructor
  · intro hm
    change m.val ∈ leviParabolicRationalSubgroup i ν (R : Set Roots) Q[P].val at hm
    obtain ⟨y, hy⟩ := (Subgroup.mem_inf.mp hm).1
    have hmy : m = rationalNormOne F (M[P]) y := Subtype.ext hy.symm
    obtain ⟨a, ha, hea⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hm).2)
    have heq : (a : Points) = incl[P] m.val := hea
    have him : (a : Points) ∈ rationalImage F (Standard.parabolicHom i ν (R : Set Roots)) :=
      (mem_parabolicRationalSubgroup_iff a).mp ha
    rw [heq, ← hrim, ← hy] at him
    rw [hmy]
    exact (Fam).rationalNormOne_mem_of_map_mem hle y him
  · intro hm
    change m.val ∈ leviParabolicRationalSubgroup i ν (R : Set Roots) Q[P].val
    obtain ⟨y, hy⟩ := (Fam).exists_rational_of_mem_parabolicRationalNormOne hle hm
    have him := (Fam).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle hm
    rw [hrim] at him
    let a : rationalSubgroup F G := ⟨_, rationalImage_le_rationalSubgroup _ him⟩
    exact Subgroup.mem_inf.mpr ⟨⟨y, hy.symm⟩, Subgroup.mem_comap.mpr
      (Subgroup.mem_map.mpr ⟨a, (mem_parabolicRationalSubgroup_iff a).mpr him, rfl⟩)⟩

set_option maxHeartbeats 9000000 in
/-- Integrating the split-central weight multiplies all lower parabolic
terms by the same scalar. The scalar is the integral of the weight times a
positive normalization constant for the central coordinates and Haar measure. -/
theorem exists_leviWeightedTerm_eq_normOne (P : Finset Roots) (hP : P ⊆ simpleFinset ν hG hi)
    (μM : Measure (AdelicGroupPoints F M[P])) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[P])
    (β : (Fin n → ℝ) → ℝ) (hβi : Integrable β) (hβm : Measurable β) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ {R : Finset Roots} (_hRP : R ⊆ P) (hle : Q[R] ≤ Q[P])
      (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ},
      Continuous φ → Inv[P,φ] → Continuous ψ → Inv[P,ψ] →
      ∀ (x x' : ComplexCharacterParameter F P[P]), x + parameterConj F _ x' = 0 →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[P], ∀ z : Points,
        φ (incl[P] a * z) = parameterPower F _ x (map F _ _ ((Fam).l Q[P]) a) * φ z) →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[P], ∀ z : Points,
        ψ (incl[P] a * z) = parameterPower F _ x' (map F _ _ ((Fam).l Q[P]) a) * ψ z) →
      let τker (g : K) (m : normOneSubgroup F M[P]) :=
        leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m.val) g.val
      let weighted (g : K) (m : AdelicGroupPoints F M[P]) :=
        (β (parameterCoordinates F _ e (characterLog F _ (toP[P] m))) : ℂ) *
          leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m) g.val
      let Γ := leviParabolicRationalSubgroup i ν (R : Set Roots) Q[P].val
      let quotientMeasure := leviParabolicQuotientMeasure i ν (R : Set Roots) Q[P].val μM
      Integrable (fun z : K × LeftCosetSpace Γ[P,R,hle] => τker z.1 z.2.out) ((dk).prod μR[P,R,hle]) →
      Integrable (fun z : K × LeftCosetSpace Γ => weighted z.1 z.2.out) ((dk).prod quotientMeasure) ∧
      (∫ z : K × LeftCosetSpace Γ, weighted z.1 z.2.out ∂((dk).prod quotientMeasure)) =
        (c : ℂ) * ((∫ y, β y) : ℂ) *
          ∫ z : K × LeftCosetSpace Γ[P,R,hle], τker z.1 z.2.out ∂((dk).prod μR[P,R,hle]) := by
  have hM : IsConnectedReductive M[P] := ((Fam).isCompatible Q[P]).levi.isConnectedReductive
  have : IsAffineHom (M[P]).X.hom := hM.isAffineHom
  let A := (Fam).A Q[P]
  let a := (Fam).a Q[P]
  have ha : IsSplitComponent a := ((Fam).isCompatible Q[P]).splitComponent
  have hl : IsRationalLeviSubgroup ((Fam).l Q[P]) := ((Fam).isCompatible Q[P]).levi
  obtain ⟨I, hI, ⟨eA⟩⟩ := ha.1.1.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨hiA, hfi⟩ := characterRestriction F M[P] hM A a ha
  let : (characterRestrict a).range.FiniteIndex := hfi
  have hcA : IsCentral a := ha.1.2
  let dA := normalizedPositiveHaarMeasure F M[P] A a hiA I eA hcA
  have : SigmaFinite dA := normalizedPositiveHaarMeasure_sigmaFinite F M[P] A a hiA I eA hcA
  have : dA.IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure F M[P] A a hiA I eA hcA
  let fA := InducedInnerProductGram.torusCoordinateHomeomorph ((Fam).l Q[P]) e A a hiA I eA hl
  let : IsTopologicalGroup (intrinsicSubgroup F A) := positiveIsTopologicalGroup F A I eA
  have : (Measure.map fA dA).IsAddHaarMeasure :=
    InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul dA fA
      (InducedInnerProductGram.torusCoordinateHomeomorph_mul ((Fam).l Q[P]) e A a hiA I eA hl)
  let cA : ℝ≥0 := Measure.addHaarScalarFactor (Measure.map fA dA) volume
  let cM : ℝ≥0 := Measure.haarScalarFactor μM Measure.haar
  have hcApos : 0 < cA := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hcMpos : 0 < cM := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hmap : Measure.map fA dA = cA • (volume : Measure (Fin n → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let w (y : Fin n → ℝ) := (β y : ℂ)
  have hwi : Integrable w := Complex.ofRealCLM.integrable_comp hβi
  have hwa : Integrable (w ∘ fA) dA := by
    apply (integrable_map_equiv fA.toMeasurableEquiv w).mp
    change Integrable w (Measure.map fA dA)
    rw [hmap]
    exact hwi.smul_measure_nnreal
  have hwint : ∫ b, w (fA b) ∂dA = (cA : ℂ) * ((∫ y, β y) : ℂ) := by
    have hwmap : (∫ y, w y ∂Measure.map fA dA) = ∫ b, w (fA b) ∂dA :=
      integral_map_equiv fA.toMeasurableEquiv w
    refine hwmap.symm.trans ?_
    rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  refine ⟨cM * cA, mul_pos hcMpos hcApos, ?_⟩
  intro R hRP hle Tp ω φ ψ hφc hφ hψc hψ x x' hxx' hφx hψx τker weighted Γ quotientMeasure hint
  let Γ' : Subgroup (AdelicGroupPoints F M[P]) := Γ
  let Γ₁ := Γ[P,R,hle]
  let M₁ := normOneSubgroup F M[P]
  have hcomap : Γ'.comap M₁.subtype = Γ₁ := leviParabolicRationalSubgroup_comap_normOne hG hi hν hle hP hRP
  have hΓrat : Γ' ≤ rationalSubgroup F M[P] := inf_le_left
  have hΓ : _root_.IsDiscrete (Γ' : Set (AdelicGroupPoints F M[P])) :=
    (AdelicGroupPoints.isDiscrete_rationalSubgroup F M[P]).mono hΓrat
  have hΓ₁ : ∀ g₀ ∈ Γ', g₀ ∈ M₁ := fun _ h => rationalSubgroup_le_normOneSubgroup F M[P] (hΓrat h)
  let hdisc : _root_.IsDiscrete ((Γ'.comap M₁.subtype : Subgroup M₁) : Set M₁) := by
    rw [hcomap]
    exact isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,hle]
  let Y (m : AdelicGroupPoints F M[P]) := parameterCoordinates F _ e (characterLog F _ (toP[P] m))
  let pairker (k : K) (m : AdelicGroupPoints F M[P]) :=
    leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m) k.val
  have hYm : Measurable Y := ((continuous_parameterCoordinates e).comp
    ((continuous_characterLog F (P[P])).comp (toP[P]).continuous)).measurable
  have hYmul (r : AdelicGroupPoints F M[P]) (hr : r ∈ M₁) (m : AdelicGroupPoints F M[P]) :
      Y (r * m) = Y m := by
    simp only [Y, characterLog_map_mul_left ((Fam).l Q[P]) hr]
  have hφU := fun S (hSR : S ⊆ R) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hφ).2
  have hψU := fun S (hSR : S ⊆ R) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hψ).2
  have hΓim (g₀ : AdelicGroupPoints F M[P]) (hg₀ : g₀ ∈ Γ') :
      incl[P] g₀ ∈ rationalImage F (Standard.parabolicHom i ν (R : Set Roots)) := by
    obtain ⟨q, hq, he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hg₀).2)
    exact (show (q : Points) = incl[P] g₀ from he) ▸ (mem_parabolicRationalSubgroup_iff q).mp hq
  have hker (k : K) (m : M₁) : pairker k m.val = τker k m := rfl
  have hGm : Measurable (fun z : K × AdelicGroupPoints F M[P] => pairker z.1 z.2) := by
    have h₁ := measurable_leviPairingKernel hG hi hν D hK hρ hRP hP Tp ω
      hφc.measurable hψc.measurable hφU hψU
    have h₂ : Measurable (fun z : K × AdelicGroupPoints F M[P] =>
        ((incl[P] z.2 : Points), (z.1.val : Points))) :=
      ((incl[P]).continuous.measurable.comp measurable_snd).prodMk
        (measurable_subtype_coe.comp measurable_fst)
    have h₃ := h₁.comp h₂
    exact h₃
  have hGΓ (k : K) (g₀ : AdelicGroupPoints F M[P]) (hg₀ : g₀ ∈ Γ') (m : AdelicGroupPoints F M[P]) :
      pairker k (g₀ * m) = pairker k m := by
    simp only [pairker, map_mul]
    exact leviPairingKernel_rational_mul hG hi hν D hK hρ hRP hP Tp ω
      (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hφ).1
      (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hψ).1
      (hΓim g₀ hg₀) _ _
  have hGA (k : K) (m : M₁) (b : intrinsicSubgroup F A) :
      pairker k (m.val * positivePointMap F M[P] A a b) = pairker k m.val := by
    let p := positivePointMap F M[P] A a b
    have hp : p ∈ RestrictionSplitCentre.canonicalSubgroup F M[P] := by
      rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup ha]
      exact ⟨b.val, b.property, rfl⟩
    obtain ⟨v, hv, hH⟩ := exists_height_canonical_mul_family hG hi hν hK hρ hP hp
    have h₁ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRP hP Tp hφc hφ hp
      (hφx p hp) (incl[P] m.val * k.val)
    have h₂ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRP hP Tp hψc hψ hp
      (hψx p hp) (incl[P] m.val * k.val)
    rw [← mul_assoc] at h₁ h₂
    have hPΔ : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
    change pairker k (m.val * p) = pairker k m.val
    rw [← (positivePointMap_commute F M[P] A a hcA b m.val).eq]
    simp only [pairker, map_mul]
    rw [leviPairingKernel_mul_of_height_add hG hi hν D hK hρ hRP hPΔ Tp ω φ ψ hv (hH _) h₁ h₂,
      StandardParabolicFamily.conj_parameterPower, ← parameterPower_add, hxx', parameterPower_zero, one_mul]
  have hsplit := integrable_iff_and_integral_weight_eq a hiA I eA hcA dk Γ' hΓ hΓ₁ hdisc μM fA
    (Y := Y) hYm (fun g₀ hg₀ m => hYmul g₀ (hΓ₁ g₀ hg₀) m)
    (fun m b => by
      rw [hYmul m.val m.2]
      exact (InducedInnerProductGram.torusCoordinateHomeomorph_apply ((Fam).l Q[P]) e A a hiA I eA hl b).symm)
    (G₀ := pairker) hGm hGΓ hGA
    (θ := w) (Complex.measurable_ofReal.comp hβm)
  let dm := (Measure.haar : Measure M₁).restrict
    (LeftCosetSpace.fundamentalDomain Γ₁ (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,hle]))
  have hd : (((cM : ℝ≥0∞) • (Measure.haar : Measure M₁)).restrict
      (LeftCosetSpace.fundamentalDomain (Γ'.comap M₁.subtype) hdisc)) = (cM : ℝ≥0∞) • dm := by
    rw [Measure.restrict_smul]
    congr 1
    have hfd : ∀ (H₁ H₂ : Subgroup M₁) (_ : H₁ = H₂) (d₁ : _root_.IsDiscrete (H₁ : Set M₁))
        (d₂ : _root_.IsDiscrete (H₂ : Set M₁)),
        LeftCosetSpace.fundamentalDomain H₁ d₁ = LeftCosetSpace.fundamentalDomain H₂ d₂ := by
      rintro H₁ H₂ rfl d₁ d₂
      rfl
    exact congrArg (Measure.restrict Measure.haar) (hfd _ _ hcomap _ _)
  rw [hd] at hsplit
  let q := LeftCosetSpace.mk Γ₁
  have hq : MeasurePreserving q dm μR[P,R,hle] := ⟨LeftCosetSpace.measurable_mk Γ₁, rfl⟩
  let : SigmaCompactSpace M₁ := (isClosed_normOneSubgroup F M[P]).sigmaCompactSpace
  let : SFinite dm := by
    unfold dm
    infer_instance
  let : SFinite μR[P,R,hle] := by
    unfold LeftCosetSpace.haarQuotientMeasure LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  have hmq := (MeasurePreserving.id dk).prod hq
  have hτLeft (k : K) (r : M₁) (hr : r ∈ Γ₁) (m : M₁) :
      τker k (r * m) = τker k m := by
    have hr' : r.val ∈ Γ' := by
      change r ∈ Γ'.comap M₁.subtype
      rwa [hcomap]
    simpa only [← Subgroup.coe_mul, hker] using hGΓ k r.val hr' m.val
  have hqeq (z : K × M₁) : τker z.1 (q z.2).out = pairker z.1 z.2.val := by
    exact (LeftCosetSpace.out_mk_of_invariant Γ₁ (τker z.1) (hτLeft z.1) z.2).trans (hker z.1 z.2).symm
  have hkerI : Integrable (fun z : K × M₁ => pairker z.1 z.2.val) ((dk).prod dm) :=
    ((hmq.integrable_comp hint.aestronglyMeasurable).mpr hint).congr (ae_of_all _ hqeq)
  have hkerE : (∫ z : K × M₁, pairker z.1 z.2.val ∂((dk).prod dm)) =
      ∫ z : K × LeftCosetSpace Γ₁, τker z.1 z.2.out ∂((dk).prod μR[P,R,hle]) := by
    rw [← hmq.map_eq, integral_map hmq.measurable.aemeasurable (by rw [hmq.map_eq]; exact hint.aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun z => (hqeq z).symm)
  have hkerI' : Integrable (fun z : K × M₁ => pairker z.1 z.2.val) ((dk).prod (cM • dm)) := by
    rw [Measure.prod_smul_right]
    exact hkerI.smul_measure_nnreal
  have hI' := hsplit.1.mpr ((hkerI'.mul_prod hwa).congr (ae_of_all _ fun _ => mul_comm _ _))
  have hval : (∫ z : K × LeftCosetSpace Γ', w (Y z.2.out) * pairker z.1 z.2.out
        ∂((dk).prod (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ μM))) =
      (((cM * cA : ℝ≥0) : ℝ) : ℂ) * ((∫ y, β y) : ℂ) *
        ∫ z : K × LeftCosetSpace Γ₁, τker z.1 z.2.out ∂((dk).prod μR[P,R,hle]) := by
    rw [hsplit.2]
    have hpm : (∫ v, (fun p : K × M₁ => pairker p.1 p.2.val) v.1 * (fun b => w (fA b)) v.2
          ∂(((dk).prod ((cM : ℝ≥0∞) • dm)).prod dA)) =
        (∫ p : K × M₁, pairker p.1 p.2.val ∂((dk).prod ((cM : ℝ≥0∞) • dm))) * ∫ b, w (fA b) ∂dA :=
      integral_prod_mul (L := ℂ) (fun p : K × M₁ => pairker p.1 p.2.val) (fun b => w (fA b))
    have hcomm : (∫ v, w (fA v.2) * pairker v.1.1 v.1.2.val ∂(((dk).prod ((cM : ℝ≥0∞) • dm)).prod dA)) =
        ∫ v, (fun p : K × M₁ => pairker p.1 p.2.val) v.1 * (fun b => w (fA b)) v.2
          ∂(((dk).prod ((cM : ℝ≥0∞) • dm)).prod dA) :=
      integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)
    refine hcomm.trans (hpm.trans ?_)
    rw [Measure.prod_smul_right, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, hkerE,
      hwint, NNReal.coe_mul, Complex.ofReal_mul]
    ring
  exact ⟨hI', hval⟩

end Langlands.Global.ArthurTruncation
