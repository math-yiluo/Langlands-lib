import Langlands.Analysis.PolynomialExponentialVanishingDerivative
import Langlands.Global.AdelicLeviLinearPairingSampledAdjoint
import Langlands.Global.AdelicLeviCentreConstantTermProfile
import Langlands.Global.AdelicLeviPairingContinuationComparison
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableProof
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof
import Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay

/-! # The common sampled value of the two regularized Levi pairings -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative Langlands.Analysis Langlands.Analysis.Meromorphic
  RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (P : Finset (characterLattice T))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "J" => Q[P]
local notation "M" => (Fam).M J
local notation "emb" => (Fam).l J ≫ (Fam).p J
local notation "lev" => map F M G emb
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "aut" => (Fam).IsAutomorphicOn hsmooth Kinf rho J
local notation "hsM" => (Fam).leviSmooth J
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsmooth
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "UM" => AdelicEnvelopingAlgebra F M hsM
local notation "ZM" => AdelicEnvelopingCenter F M hsM
local notation "j∞" => (lev).toMonoidHom.comp (ofInfinite F M).toMonoidHom
local notation "Param[" R "]" => ComplexCharacterParameter F ((Fam).P Q[R])
local notation "Ω" => V T →ₗ[ℝ] ℂ
local notation "pR[" R "]" => ((Fam).intrinsicStandardFamily J).p
  ((Fam).intrinsicStandardIndex J Q[(R).val] (lowerLeviFinsetIndex_le hG hi hν R))
local notation "Γ[" R "]" => parabolicRationalNormOneSubgroup pR[R]
local notation "μR[" R "]" => LeftCosetSpace.haarQuotientMeasure Γ[R]
  (isDiscrete_parabolicRationalNormOneSubgroup pR[R])
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "uPair" => relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P
local notation "avg" => relativeLeviLinearPairingAverage hG hi hν D hK hρ P
local notation "extn" => translatedLeviEnvelopingExtension hG hi hν hsmooth P

local instance : IsAffineHom (M).X.hom := ((Fam).isCompatible J).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (M).X.left := (Fam).affineM J
local instance : LocallyOfFiniteType (M).X.hom := (Fam).finiteTypeM J

/-- The covariance on the split centre used in weighting the Levi integral. -/
def HasLeviSplitCovariance (S : Set Roots) (f : Points → ℂ)
    (χ : ComplexCharacterParameter F (Standard.parabolicScheme i ν S)) : Prop :=
  ∀ a ∈ canonicalSubgroup F (Standard.leviScheme i ν S), ∀ g,
    f (map F _ G (Standard.leviToParabolic i ν S ≫ Standard.parabolicHom i ν S) a * g) =
      parameterPower F _ χ (map F _ _ (Standard.leviToParabolic i ν S) a) * f g

set_option maxHeartbeats 3000000 in
/-- For one standard Levi and a positive-size closed representation, the
zero values of the two weighted continuations agree. -/
theorem exists_regularizedLeviCentreAdjoint (hP : P ⊆ simpleFinset ν hG hi)
    (hmax : IsMaximalCompactSubgroup F G K) (hClosed : IsClosedSubgroup rho) (hN : 0 < N)
    (hKstd : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hKpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) :
    ∃ c : ℝ, ∀ (Tp : V T), (∀ α ∈ Δ, c < eval T α Tp) →
      ∀ (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (P : Set Roots)))), μM.IsHaarMeasure →
      ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (P : Set Roots)))
        (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
      ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (P : Set Roots))),
        x + parameterConj F _ x' = 0 →
      ∀ {φ ψ φ' ψ' : Points → ℂ}, aut φ → aut ψ →
        HasLeviSplitCovariance (P : Set Roots) φ x → HasLeviSplitCovariance (P : Set Roots) ψ x' →
      ∀ z : ZM, HasLeviCentreLeftAction hsM calcM j∞ z φ φ' →
        HasLeviCentreLeftAction hsM calcM j∞ (adelicCenterAdjoint hsM z) ψ ψ' →
      ∀ (k k' : P.powerset → ℕ) (b : ℕ)
        (lam : ∀ R : P.powerset, Fin (k R) → Param[R.val])
        (lam' : ∀ R : P.powerset, Fin (k' R) → Param[R.val])
        (f : ∀ R : P.powerset, Fin (k R) → Points → ℂ)
        (f' : ∀ R : P.powerset, Fin (k' R) → Points → ℂ),
      (∀ (R : P.powerset) (j : Fin (k R)), (Fam).HasPolynomialOrbit Q[R.val] (lam R j) b (f R j)) →
      (∀ (R : P.powerset) (j : Fin (k' R)), (Fam).HasPolynomialOrbit Q[R.val] (lam' R j) b (f' R j)) →
      (∀ R : P.powerset, (Fam).constantTerm Q[R.val] φ = ∑ j, f R j) →
      (∀ R : P.powerset, (Fam).constantTerm Q[R.val] ψ = ∑ j, f' R j) →
      (∀ R : P.powerset, HasRegularRelativePairLabels hG hi hν D (SQ := P) (lam R) (lam' R)) →
      ∀ v v' : ℂ,
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' φ' ψ 0 v →
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' φ ψ' 0 v' →
        v = v' := by
  obtain ⟨cΓ, hcΓ⟩ := relativeTruncationGammaTermIntegrable F G T i ν hG hi hν D hρ K
    hmax hK hKstd hKpos rho hsmooth hClosed
  obtain ⟨cD, hcD⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay
    relativeTruncationRapidDecay hG hi hν D hρ hmax hK hKstd hKpos rho hsmooth hClosed
  obtain ⟨cC, hcC⟩ := exists_relativeLeviLinearPairingAverage_zeroCoefficient hG hi hν D hK hρ P hP
    hmax rho hsmooth hClosed
  obtain ⟨cA, hcA⟩ := exists_relativeLeviLinearPairing_sampledAdjoint hG hi hν D hK hρ rho hsmooth P
    hP hmax hClosed hN
  let c := max (max cΓ cD) (max cC cA)
  refine ⟨c, ?_⟩
  intro Tp hReg μM hμM n e β hβc hβs x x' hxx' φ ψ φ' ψ' hφ hψ hφx hψx z hz hz'
    k k' b lam lam' f f' hf hf' hdec hdec' hedge v v' hv hv'
  let : μM.IsHaarMeasure := hμM
  let : LocallyOfFiniteType (Standard.leviScheme i ν (P : Set Roots)).X.hom :=
    (Standard.isClosedSubgroup_leviHom i ν (P : Set Roots)).locallyOfFiniteType
  let : SFinite μM := inferInstance
  have hRΓ (α : Roots) (ha : α ∈ Δ) : cΓ < eval T α Tp :=
    ((le_max_left cΓ cD).trans (le_max_left (max cΓ cD) (max cC cA))).trans_lt (hReg α ha)
  have hRD (α : Roots) (ha : α ∈ Δ) : cD < eval T α Tp :=
    ((le_max_right cΓ cD).trans (le_max_left (max cΓ cD) (max cC cA))).trans_lt (hReg α ha)
  have hRC (α : Roots) (ha : α ∈ Δ) : cC < eval T α Tp :=
    ((le_max_left cC cA).trans (le_max_right (max cΓ cD) (max cC cA))).trans_lt (hReg α ha)
  have hRA (α : Roots) (ha : α ∈ Δ) : cA < eval T α Tp :=
    ((le_max_right cC cA).trans (le_max_right (max cΓ cD) (max cC cA))).trans_lt (hReg α ha)
  let heq : (P : Set Roots) = (J).val := (finsetIndex_val_eq hG hi hν hP).symm
  have hKJ : IsIwasawaCompact ((Fam).p J) K := by
    change IsIwasawaCompact (Standard.parabolicHom i ν (J).val) K
    rw [← heq]
    exact hKstd ⟨P, Finset.mem_powerset.mpr hP⟩
  have hφ' : aut φ' := IsAutomorphicFunctionOn.leviCentreLeftAction hsmooth calcG (Fam) J hsM calcM
    rho hmax hKJ hClosed hG hφ hz
  have hψ' : aut ψ' := IsAutomorphicFunctionOn.leviCentreLeftAction hsmooth calcG (Fam) J hsM calcM
    rho hmax hKJ hClosed hG hψ hz'
  let hL := ((Fam).isCompatible J).levi.isConnectedReductive
  have hCovDiff (S : Set Roots) (hS : S = (J).val) {θ θ' : Points → ℂ} {a : ZM}
      (ha : HasLeviCentreLeftAction hsM calcM j∞ a θ θ')
      (χ : ComplexCharacterParameter F (Standard.parabolicScheme i ν S)) :
      HasLeviSplitCovariance S θ χ → HasLeviSplitCovariance S θ' χ := by
    subst S
    intro h m hm
    exact ha.levi_mul (j := (lev).toMonoidHom) hL m
      (parameterPower F _ χ (map F _ _ ((Fam).l J) m)) (h m hm)
  have hφ'x := hCovDiff (P : Set Roots) heq hz x hφx
  have hψ'x := hCovDiff (P : Set Roots) heq hz' x' hψx
  have hlab (S : Set Roots) (hS : S = (J).val) :
      (∃ (y y' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S)),
        y + parameterConj F _ y' = 0 ∧ HasLeviSplitCovariance S φ y ∧ HasLeviSplitCovariance S ψ y') →
      ∃ (y y' : Param[P]), y + parameterConj F _ y' = 0 ∧
        HasLeviSplitCovariance (J).val φ y ∧ HasLeviSplitCovariance (J).val ψ y' := by
    subst S
    exact id
  obtain ⟨y, y', hyy', hφy, hψy⟩ := hlab (P : Set Roots) heq ⟨x, x', hxx', hφx, hψx⟩
  have hRP (R : P.powerset) : R.val ⊆ P := Finset.mem_powerset.mp R.property
  have hInt {u v : Points → ℂ} (hu : aut u) (hv : aut v) (R : P.powerset) (X : V T) (g : K) :
      Integrable (fun q : LeftCosetSpace Γ[R] =>
        relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp u v g 1 X q.out) μR[R] := by
    have h := hcΓ P hP R.val (hRP R) (lowerLeviFinsetIndex_le hG hi hν R)
      Measure.haar inferInstance u v hu hv g.val Tp hRΓ X
    refine h.congr (ae_of_all _ fun q => ?_)
    exact (relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ Tp u v g X q.out).symm
  choose df hdf hdφ using fun R : P.powerset => (Fam).exists_constantTerm_leviCentre_decomposition
    hsmooth calcG hsM calcM hKJ (lowerLeviFinsetIndex_le hG hi hν R) (lam R)
    hφ.2.1 hφ.1 hφ'.1 z hz (f R) (hf R) (hdec R)
  choose df' hdf' hdψ using fun R : P.powerset => (Fam).exists_constantTerm_leviCentre_decomposition
    hsmooth calcG hsM calcM hKJ (lowerLeviFinsetIndex_le hG hi hν R) (lam' R)
    hψ.2.1 hψ.1 hψ'.1 (adelicCenterAdjoint hsM z) hz' (f' R) (hf' R) (hdec' R)
  obtain ⟨CL, UL, BL, hCL, hUL, hvalL, EL, bL, hEL, hpolL⟩ :=
    hcC hφ' hψ Tp hRC k k' b lam lam' df f' hdf hf' hdφ hdec' hedge (hInt hφ' hψ)
  obtain ⟨CR, UR, BR, hCR, hUR, hvalR, ER, bR, hER, hpolR⟩ :=
    hcC hφ hψ' Tp hRC k k' b lam lam' f df' hf hdf' hdec hdψ hedge (hInt hφ hψ')
  obtain ⟨ET, hET, bT, hpolT⟩ := exists_relativeLeviFullRightTranslatedLinearPairing_difference
    hG hi hν D hK hρ P hP k k' b lam lam' hedge
  let E := (EL ∪ ER) ∪ ET
  have hE : 0 ∉ E := by simp only [E, Finset.mem_union, not_or]; exact ⟨⟨hEL, hER⟩, hET⟩
  let n₀ := max (max bL bR) bT
  let : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  let : Module.Free ℝ (V T) := Module.Free.of_divisionRing ℝ (V T)
  let chart := (Module.finBasis ℝ (V T)).equivFun.symm
  let U : Set (Fin (Module.finrank ℝ (V T)) → ℝ) :=
    ⋂ α : simpleFinset ν hG hi, {u | cA < eval T α.val (Tp + chart u)}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun α => isOpen_lt continuous_const ?_
    simp only [map_add]
    exact continuous_const.add (((eval T α.val).comp chart.toLinearMap).continuous_of_finiteDimensional)
  have hU₀ : 0 ∈ U := by
    refine Set.mem_iInter.mpr fun α => ?_
    change cA < eval T α.val (Tp + chart 0)
    rw [map_zero, add_zero]
    exact hRA α.val ((mem_simpleFinset hG hi).mp α.property)
  obtain ⟨m, point, w, hw, hkill⟩ := PolyExpLimit.exists_polynomialExponential_samples_in_chart
    chart E hE n₀ hU hU₀
  let X (j : Fin m) := chart (point j).val
  have hTpSample (j : Fin m) (α : Roots) (ha : α ∈ Δ) : cA < eval T α (Tp + X j) :=
    Set.mem_iInter.mp (point j).property ⟨α, (mem_simpleFinset hG hi).mpr ha⟩
  have hE₁ : (EL : Set Ω) ⊆ E := Finset.coe_subset.mpr
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hE₂ : (ER : Set Ω) ⊆ E := Finset.coe_subset.mpr
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hET' : (ET : Set Ω) ⊆ E := Finset.coe_subset.mpr Finset.subset_union_right
  have hD₁ : bL ≤ n₀ := (le_max_left bL bR).trans (le_max_left (max bL bR) bT)
  have hD₂ : bR ≤ n₀ := (le_max_right bL bR).trans (le_max_left (max bL bR) bT)
  have hAu {u : Points → ℂ} (hu : aut u) := automorphicFunctionUniformGrowth F G _ Kinf rho hsmooth calcG
    hG hClosed hmax.isMaximalCompact_comap_ofInfinite hN u hu
  have hT (g : K) (a a' : UM) (s : AdelicGroupPoints F M) :
      let u := extn hφ.2.1 g.val a
      let v := extn hψ.2.1 g.val a'
      (∑ j, w j * relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X j) u v g s) =
        ∑ j, w j * relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X j) u v g 1 := by
    intro u v
    let aG := translatedLeviEnvelopingOperator hG hi hν hsmooth P g.val a
    let aG' := translatedLeviEnvelopingOperator hG hi hν hsmooth P g.val a'
    have hu : aut u := IsAutomorphicFunctionOn.envelopingSliceOperator hsmooth calcG hφ (hAu hφ) aG
    have hv : aut v := IsAutomorphicFunctionOn.envelopingSliceOperator hsmooth calcG hψ (hAu hψ) aG'
    have huy : HasLeviSplitCovariance (J).val u y := fun a ha =>
      adelicSliceOperatorValue_leftCovariance hφ.2.1 _
        (fun s₀ q => plotSmoothEnvelopingAction_leftTranslation calcG s₀ aG q) _ _ (hφy a ha)
    have hvy : HasLeviSplitCovariance (J).val v y' := fun a ha =>
      adelicSliceOperatorValue_leftCovariance hψ.2.1 _
        (fun s₀ q => plotSmoothEnvelopingAction_leftTranslation calcG s₀ aG' q) _ _ (hψy a ha)
    choose uP huP hudecomp using fun R : P.powerset => (Fam).exists_constantTerm_enveloping_decomposition
      hsmooth calcG (lowerLeviFinsetIndex_le hG hi hν R) (lam R) hφ.2.1 hφ.1 aG (f R) (hf R) (hdec R)
    choose vP hvP hvdecomp using fun R : P.powerset => (Fam).exists_constantTerm_enveloping_decomposition
      hsmooth calcG (lowerLeviFinsetIndex_le hG hi hν R) (lam' R) hψ.2.1 hψ.1 aG' (f' R) (hf' R) (hdec' R)
    have hpoly := hpolT Tp u v hu.2.1.1 hu.1 hv.2.1.1 hv.1 y y' hyy' huy hvy
      uP vP huP hvP hudecomp hvdecomp g (fun R Y => hInt hu hv R Y g) s
    have hzero := hkill _ ((hpoly.mono_exponents hET').mono_bound (le_max_right (max bL bR) bT))
    simp only [mul_sub, Finset.sum_sub_distrib] at hzero
    exact sub_eq_zero.mp hzero
  have hPoint := hcA w (fun j => Tp + X j) hTpSample hφ hψ hφ' hψ' z hz hz' hT
  have hAveraged {u v : Points → ℂ} (hu : aut u) (hv : aut v) (A : ℂ)
      (hShape : IsPolyExpWithin (E : Set Ω) n₀ (fun Y => avg (Tp + Y) u v - A)) :
      A = ∫ g : K, ∑ j, w j * uPair (Tp + X j) u v g 1 ∂dk := by
    have hI (j : Fin m) := integrable_relativeLeviLinearPairing_compact hG hi hν D hK hρ P hP
      hmax rho hsmooth hu hv Tp (X j) (hInt hu hv)
    have hzero := hkill _ hShape
    have hsum : (∑ j, w j * avg (Tp + X j) u v) = A := by
      apply sub_eq_zero.mp
      simpa only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul] using hzero
    refine hsum.symm.trans ?_
    rw [integral_finsetSum _ (fun j _ => (hI j).const_mul _)]
    simp only [integral_const_mul]
    rfl
  have hCL0 := hAveraged hφ' hψ (CL 0) ((hpolL.mono_exponents hE₁).mono_bound hD₁)
  have hCR0 := hAveraged hφ hψ' (CR 0) ((hpolR.mono_exponents hE₂).mono_bound hD₂)
  have hCeq : CL 0 = CR 0 := hCL0.trans ((integral_congr_ae (ae_of_all _ hPoint)).trans hCR0.symm)
  obtain ⟨scale, -, hWeight⟩ := exists_hasRegularizedLeviPairing_of_normOneContinuation hG hi hν D hK hρ
    hP μM e β (hβc.integrable_of_hasCompactSupport hβs) hβc.measurable
  have hRealize {u v : Points → ℂ} (hu : aut u) (hv : aut v)
      (hux : HasLeviSplitCovariance (P : Set Roots) u x)
      (hvx : HasLeviSplitCovariance (P : Set Roots) v x')
      (C : Ω → ℂ) (U' : Set Ω) (B : ℝ) (hCU : IsMeromorphicInCoordinatesOn C U') (hU' : 0 ∈ U')
      (hval : ∀ ω ∈ negativeCorootParameters ν D B,
        (∀ R : P.powerset, Integrable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp u v ω)
          ((dk).prod μR[R])) →
        C ω = ∑ R : P.powerset, ∫ z, normOneLeviTwistedTerm hG hi hν D hK hρ R Tp u v ω z ∂((dk).prod μR[R])) :
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' u v 0
        ((scale : ℂ) * ((∫ t, β t) : ℂ) * C 0) := by
    choose a ha hB using fun R : P.powerset => exists_negativeCorootParameters_normOneLeviTerm
      hG hi hν D hK hρ hP R Tp rho hsmooth hClosed
      (fun f hf => hcD R.val ((hRP R).trans hP) f hf Tp hRD) hu hv
    let C₀ := max B (∑ R, a R)
    let W := negativeCorootParameters ν D C₀
    apply hWeight Tp hu.2.1.1 hu.1 hv.2.1.1 hv.1 x x' hxx' hux hvx C U' W hCU hU'
      (negativeCorootParameters_nonempty hG hi hν D C₀)
      (fun _ chart₀ => isOpen_preimage_negativeCorootParameters hG hi D C₀ chart₀)
    intro ω hω
    have hmem {b : ℝ} (hb : b ≤ C₀) : ω ∈ negativeCorootParameters ν D b :=
      fun α => (hω α).trans_le (neg_le_neg hb)
    have hI (R : P.powerset) := hB R ω (hmem ((Finset.single_le_sum (fun R _ => ha R)
      (Finset.mem_univ R)).trans (le_max_right _ _)))
    exact ⟨hI, hval ω (hmem (le_max_left _ _)) hI⟩
  have hVL := hRealize hφ' hψ hφ'x hψx CL UL BL hCL hUL hvalL
  have hVR := hRealize hφ hψ' hφx hψ'x CR UR BR hCR hUR hvalR
  have e₁ := regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK hρ μM Tp e β x x' hP φ' ψ hv
  have e₂ := regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK hρ μM Tp e β x x' hP φ' ψ hVL
  have e₃ := regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK hρ μM Tp e β x x' hP φ ψ' hVR
  have e₄ := regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK hρ μM Tp e β x x' hP φ ψ' hv'
  exact (e₁.symm.trans e₂).trans
    ((congrArg (fun A => (scale : ℂ) * ((∫ t, β t) : ℂ) * A) hCeq).trans (e₃.symm.trans e₄))

end Langlands.Global.ArthurTruncation
