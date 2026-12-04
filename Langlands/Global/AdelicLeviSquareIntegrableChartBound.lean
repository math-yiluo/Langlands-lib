import Langlands.Global.AdelicLeviPairingKernelOfFunctions
import Langlands.Global.AdelicNormOneSiegelPerturbedMass
import Langlands.Global.AdelicNormOneLeviLocalDerivative
import Langlands.Global.AdelicSiegelHalfModulus
import Langlands.Global.AdelicIntrinsicParabolicHalfModulus

/-! # Pointwise bound for untruncated inducing forms in relative Levi charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors

namespace StandardParabolicFamily

section CompactPowers

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ fam.T)

local notation "M" => fam.M J
local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
local notation "xG" => fun x : intrinsicSubgroup F Tm =>
  map F M G (fam.l J ≫ fam.p J) (positiveMap F M fam.T (fam.torus J) Tm k x)

include hK in
set_option maxHeartbeats 1000000 in
/-- The torus factor and its inverse fit into powers of a fixed compact set of
the ambient group. The necessary power is at most linear in the root log size. -/
private theorem exists_chartTorus_compact_powers
    (hsetup : IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν Tm k) :
    ∃ (V₀ : Set (AdelicGroupPoints F G)) (C : ℝ), IsCompact V₀ ∧ 0 ≤ C ∧
      ∀ x : intrinsicSubgroup F Tm, ∃ n : ℕ,
        (n : ℝ) ≤ C * siegelRootLogSize (fam.torus J) fam.ν k x + 2 ∧
        xG x ∈ V₀ ^ n ∧ (xG x)⁻¹ ∈ V₀ ^ n := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := fam.maximalSplit.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  let χ := coordinateCharacter F I fam.T e
  let logT := positiveLogCoordinateEquiv F fam.T I e
  let emb := (map F fam.T.toGrp G fam.i).toMonoidHom.comp (intrinsicSubgroup F fam.T).subtype
  let box : Set (I → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  let decode : (I → ℝ) → AdelicGroupPoints F G :=
    fun v => emb (logT.symm (Multiplicative.ofAdd v))
  let V₀ := decode '' box
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hdecode : Continuous decode :=
    ((map F fam.T.toGrp G fam.i).continuous.comp continuous_subtype_val).comp logT.symm.continuous
  have hinv : ∀ a ∈ V₀, a⁻¹ ∈ V₀ := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨-v, ?_, ?_⟩
    · intro j _
      change -(v j) ∈ Set.Icc (-1 : ℝ) 1
      have h : v j ∈ Set.Icc (-1 : ℝ) 1 := hv j (Set.mem_univ _)
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · change emb (logT.symm ((Multiplicative.ofAdd v)⁻¹)) = _
      rw [map_inv, map_inv]
  choose c hc hbound using fun j : I => fam.exists_abs_le_of_mem_corootSubspace J (eval fam.T (χ j))
  let C := ∑ j, c j
  refine ⟨V₀, C, hbox.image hdecode, Finset.sum_nonneg fun j _ => hc j, fun x => ?_⟩
  let a : intrinsicSubgroup F fam.T :=
    ⟨map F Tm.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) x.val,
      map_intrinsicSubgroup_le F Tm fam.T k ⟨x.val, x.property, rfl⟩⟩
  have ha : emb a = xG x := (fam.map_positiveMap_eq J k x).symm
  let H := fam.minimalHeight hK (xG x)
  let logSize := siegelRootLogSize (fam.torus J) fam.ν k x
  have hlogSize : 0 ≤ logSize := zero_le_one.trans (one_le_siegelRootLogSize _ _ _ _)
  have hH := fam.minimalHeight_positiveMap_mem J hK k hsetup x
  have hroots (β : characterLattice fam.T) (hβ : β ∈ J.val) :
      |eval fam.T β H| ≤ logSize := by
    change |eval fam.T β (fam.minimalHeight hK (xG x))| ≤ _
    rw [fam.eval_minimalHeight_positiveMap J hK k x β]
    exact fam.abs_characterLog_le_siegelRootLogSize J k x hβ
  let v : I → ℝ := (logT a).toAdd
  have hv (j : I) : |v j| ≤ C * logSize := by
    have hvEq : v j = eval fam.T (χ j) H := by
      change characterLog F fam.T.toGrp a.val (χ j) = eval fam.T (χ j) (fam.minimalHeight hK (xG x))
      rw [fam.eval_minimalHeight_positiveMap J hK k x (χ j), characterLog_map]
      rfl
    rw [hvEq]
    exact (hbound j _ hH _ hlogSize hroots).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ j)) hlogSize)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hc j
  let n := ⌈C * logSize⌉₊ + 1
  have hn : 0 < (n : ℝ) := by
    dsimp only [n]
    positivity
  have hnlo : C * logSize ≤ (n : ℝ) := by
    exact (Nat.le_ceil _).trans (by push_cast [n]; linarith)
  have hnhi : (n : ℝ) ≤ C * logSize + 2 := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hC hlogSize)
    push_cast [n]
    linarith
  let w : I → ℝ := fun j => v j / (n : ℝ)
  let a₀ := logT.symm (Multiplicative.ofAdd w)
  have ha₀ : a₀ ^ n = a := by
    apply logT.injective
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    funext j
    rw [toAdd_pow]
    change (n • w) j = v j
    rw [Pi.smul_apply, nsmul_eq_mul]
    change (n : ℝ) * (v j / (n : ℝ)) = v j
    field_simp [hn.ne']
  have hw : w ∈ box := by
    intro j _
    change -(1 : ℝ) ≤ w j ∧ w j ≤ 1
    rw [← abs_le]
    change |v j / (n : ℝ)| ≤ _
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
    exact (hv j).trans hnlo
  have hm : emb a₀ ∈ V₀ := ⟨w, hw, rfl⟩
  have hpow : (emb a₀) ^ n = xG x := by rw [← map_pow, ha₀, ha]
  refine ⟨n, hnhi, hpow ▸ Set.pow_mem_pow hm, ?_⟩
  simpa only [inv_pow, hpow] using
    (Set.pow_mem_pow (n := n) (hinv _ hm))

end CompactPowers

end StandardParabolicFamily

namespace ArthurTruncation

open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "A" => AdelicGroupPoints F G

variable {SR SQ : Finset (characterLattice T)}

set_option quotPrecheck false in
local notation "Q" => (𝓕).finsetIndex SQ
set_option quotPrecheck false in
local notation "R" => (𝓕).finsetIndex SR
set_option quotPrecheck false in
local notation "H" => (𝓕).M Q
set_option quotPrecheck false in
local notation "ι" => map F H G ((𝓕).l Q ≫ (𝓕).p Q)
set_option quotPrecheck false in
local notation "low" => (𝓕).intrinsicStandardFamily Q

omit [Mono i.hom.hom.left] in
set_option maxHeartbeats 2200000 in
/-- A square-integrable inducing form has a moderate bound on every relative Levi chart.
The multiplier in its relative split direction is the half modulus of `R`. -/
theorem hasModerateChartBound_of_squareIntegrable
    (hle : R ≤ Q) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hKmax : IsMaximalCompactSubgroup F G K)
    {ψ : A → ℂ}
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      ((𝓕).p Q) ((𝓕).iU Q) ((𝓕).l Q) ψ)
    (Ωg : Set A) (hΩg : IsCompact Ωg) :
    HasModerateChartBound hG hi hν hle ψ (fun a => ‖(𝓕).halfModulus R a.val‖) Ωg := by
  classical
  intro K' hK' Tm k hsetupM ΩN hΩN _t ΩM hΩM M₀
  let L := (𝓕).intrinsicStandardIndex Q R hle
  let M := (low).M L
  let H₁ := normOneSubgroup F H
  let jM := (low).l L ≫ (low).p L
  let mL := map F M H jM
  let pM := positiveMap F M (low).T ((low).torus L) Tm k
  let pp := positivePointMap F M ((low).A L) ((low).a L)
  let hH := ((𝓕).isCompatible Q).levi.isConnectedReductive
  let : IsAffineHom (H).X.hom := hH.isAffineHom
  let : IsAffine (H).X.left := isAffine_of_isAffineHom (H).X.hom
  let : LocallyOfFiniteType (H).X.hom := ((𝓕).isClosedSubgroup_levi Q).locallyOfFiniteType
  let : IsAffineHom (M).X.hom := ((low).isCompatible L).levi.isConnectedReductive.isAffineHom
  let hK₀ : IsIwasawaCompact ((𝓕).p (𝓕).bot) K := hK
  obtain ⟨T₀, j, hsetup⟩ := (𝓕).exists_leviSiegelAlgebraicSetup Q
  let aH := positiveMap F H (low).T (low).i T₀ j
  let δ := siegelModulus F H (low).T (low).i (low).ν T₀ j
  let logSize := siegelRootLogSize ((low).torus L) (low).ν k
  let tval : ℝ≥0 := ⟨Real.exp (min 0 (-M₀)), (Real.exp_pos _).le⟩
  let tH : ℝ≥0ˣ := Units.mk0 tval (by
    intro h
    exact (Real.exp_pos (min 0 (-M₀))).ne' (congrArg NNReal.toReal h))
  let D₀ : Set (AdelicGroupPoints F H) := Subtype.val '' ΩN
  have hD₀ : IsCompact D₀ := hΩN.image continuous_subtype_val
  let Ω₀ : Set A := ι '' (mL '' ΩM * (K' : Set (AdelicGroupPoints F H)))
  have hΩ₀ : IsCompact Ω₀ := ((hΩM.image mL.continuous).mul hK'.isCompact).image (ι).continuous
  let Ω := Ω₀ * Ωg
  have hΩ : IsCompact Ω := hΩ₀.mul hΩg
  let f := (𝓕).normOneLeviSquareDensity Q hK.isCompact ψ
  let mass := ∫⁻ q : NormOneRationalQuotient F H, f q.out ∂normOneRationalQuotientHaarMeasure F H
  obtain ⟨hf, hfInv, hmass⟩ :=
    (𝓕).normOneLeviSquareDensity_properties Q hK.isCompact rho hsmooth hcalc hψ
  obtain ⟨E, A₀, hE, hLoc⟩ :=
    (𝓕).normOneLeviLocalDerivative Q hK₀ rho hsmooth hcalc hKmax ψ hψ [] Ω hΩ
  obtain ⟨V₀, C, hV₀, hC, hPower⟩ := (low).exists_chartTorus_compact_powers L hK' k hsetupM
  obtain ⟨B, c, hB, hc, hFold⟩ :=
    exists_lintegral_perturbed_torus_mul_le_siegelModulus hH hsetup tH hD₀ hV₀ hE
  let cR : ℝ := c
  have hcR₁ : 1 ≤ cR := by
    change (1 : ℝ) ≤ (c : ℝ)
    exact_mod_cast hc
  have hcR : 0 < cR := zero_lt_one.trans_le hcR₁
  have hlog : 0 ≤ Real.log cR := Real.log_nonneg hcR₁
  let C₀ := (A₀ : ℝ) * B.toReal * mass.toReal
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C * Real.log cR, mul_nonneg hC hlog, Real.sqrt C₀ * Real.exp (2 * Real.log cR),
    by positivity, ?_⟩
  intro g hg u hu b hb x _hx y hy κ hκ xb hxb
  let bH := mL (pp b.val)
  have hb₁ : bH ∈ H₁ := b.property
  let v := (low).relativeSplitVector L ((low).relativeSplitCoordinatesEquiv L b)
  obtain ⟨bT, hbT, hbLog⟩ := (low).exists_torusPoint_relativeSplitAdelicPoint L
    ((low).relativeSplitCoordinatesEquiv L b)
  have hbEq : bH = map F (low).T.toGrp H (low).i bT.val := by
    have hrel : (low).relativeSplitAdelicPoint L ((low).relativeSplitCoordinatesEquiv L b) = bH := by
      unfold StandardParabolicFamily.relativeSplitAdelicPoint
      rw [Homeomorph.symm_apply_apply]
    exact hrel.symm.trans hbT
  have hbNorm : characterLog F H (map F (low).T.toGrp H (low).i bT.val) = 0 :=
    (characterLog_eq_zero_iff F H _).2 (hbEq ▸ hb₁)
  obtain ⟨a, ha⟩ := exists_siegelTorus_lift_of_characterLog_eq_zero_of_setup hH hsetup bT hbNorm
  have haEq : aH a = bH := by
    calc
      aH a = map F (low).T.toGrp H (low).i
          (map F T₀.toGrp (low).T.toGrp (CommGroupScheme.groupHom j) a.val) :=
        InducedInnerProductIntegrable.map_comp_apply (CommGroupScheme.groupHom j) (low).i a.val
      _ = map F (low).T.toGrp H (low).i bT.val := congrArg (map F (low).T.toGrp H (low).i) ha
      _ = bH := hbEq.symm
  have haCh : a ∈ weakSimpleRootChamber F T₀ (low).T j H (low).i (low).ν tH := by
    refine (mem_weakSimpleRootChamber_iff_log F T₀ (low).T j H (low).i (low).ν tH a).2 ?_
    intro β hβ
    have hβlog : characterLog F T₀.toGrp a.val (j ≫ β) = eval (low).T β v := calc
      _ = characterLog F (low).T.toGrp (map F T₀.toGrp (low).T.toGrp
            (CommGroupScheme.groupHom j) a.val) β :=
        (congrArg (fun z : RealCharacterDual F (low).T.toGrp => z β)
          (characterLog_map F T₀.toGrp (low).T.toGrp (CommGroupScheme.groupHom j) a.val)).symm
      _ = characterLog F (low).T.toGrp bT.val β :=
        congrArg (fun z => characterLog F (low).T.toGrp z β) ha
      _ = _ := by
        simpa only [cocharacterFunctional_apply, ← eval_eq_pair] using
          congrArg (fun z : RealCharacterDual F (low).T.toGrp => z β) hbLog
    change Real.log (Real.exp (min 0 (-M₀))) ≤ _
    rw [Real.log_exp, hβlog]
    by_cases hβL : β ∈ L.val
    · rw [(low).eval_relativeSplitVector L hβL]
      exact min_le_left _ _
    · let β' : (low).relativeSimpleRoots L :=
        ⟨β, Finset.mem_filter.mpr ⟨(mem_simpleFinset _ _).mpr hβ, hβL⟩⟩
      exact (min_le_right _ _).trans (hb β')
  let bP := map F M ((low).P L) ((low).l L) (pp b.val)
  have hbP : bP ∈ (low).positiveSplitComponent L := by
    refine ⟨b.val.val, b.val.property, ?_⟩
    exact InducedInnerProductIntegrable.map_comp_apply ((low).a L) ((low).l L) b.val.val
  have hbPh : map F ((low).P L) H ((low).p L) bP = bH :=
    (InducedInnerProductIntegrable.map_comp_apply ((low).l L) ((low).p L) (pp b.val)).symm
  have hδa : 0 ≤ δ a := (siegelModulus_pos (low).i (low).ν j a).le
  have hhalf : ‖(𝓕).halfModulus R xb.val‖ = Real.sqrt (δ a) := by
    have hq : (𝓕).halfModulus Q (map F H ((𝓕).P Q) ((𝓕).l Q) bH) = 1 :=
      InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hb₁
    have hnested := (𝓕).nestedIntrinsicHalfModulus hle xb.val
      (map F H ((𝓕).P Q) ((𝓕).l Q) bH) bP
      (hxb.trans (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q) ((𝓕).p Q) bH))
      (hxb.trans (congrArg ι hbPh.symm))
    have hbHalf := (low).halfModulus_eq_siegelSqrt_of_positiveSplitComponent
      standardNestedHalfModulusCompatibility hsetup L a ⟨bP, hbP⟩ (hbPh.trans haEq.symm)
    rw [hnested, hq, one_mul, hbHalf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  let u₁ : H₁ := ⟨u.val, by
    have huClosed := ((low).isUnipotentRadical L).1.isClosedSubgroup.comp
      ((low).isCompatible L).parabolic.isClosedSubgroup
    let : IsAffineHom ((low).U L).X.hom := huClosed.isAffineHom_source
    let : IsAffine ((low).U L).X.left := isAffine_of_isAffineHom ((low).U L).X.hom
    rcases u.property with ⟨u', hu'⟩
    change AdelicGroupPoints F ((low).U L) at u'
    change map F ((low).U L) H ((low).iU L ≫ (low).p L) u' = u.val at hu'
    rw [← hu', ← characterLog_eq_zero_iff, characterLog_map,
      characterLog_eq_zero_of_isUnipotent ((low).isUnipotentRadical L).1.isUnipotent, map_zero]⟩
  let x₁ : H₁ := mapNormOne F M H jM
    (hsetupM.positiveNormOneMap F M (low).T ((low).torus L) (low).ν Tm k x)
  let b₁ := hsetup.positiveNormOneMap F H (low).T (low).i (low).ν T₀ j a
  have hxVal : x₁.val = mL (pM x) := rfl
  have hcomm : Commute x₁.val (aH a) := by
    rw [haEq, hbEq, hxVal, (low).map_positiveMap_eq L k x]
    exact (Commute.all _ _).map (map F (low).T.toGrp H (low).i)
  obtain ⟨n, hn, hxn, hxinv⟩ := hPower x
  let z := u₁ * (b₁ * x₁)
  let g' := ι (mL y * κ) * g
  have hg' : g' ∈ Ω :=
    Set.mul_mem_mul ⟨_, Set.mul_mem_mul ⟨y, hy, rfl⟩ hκ, rfl⟩ hg
  have hpoint : ι z.val * g' =
      ι (u.val * (bH * mL (pM x * y)) * κ) * g := by
    have haEq' : positiveMap F H (low).T (low).i T₀ j a = bH := haEq
    simp only [z, g', Subgroup.coe_mul, u₁, b₁, IsSiegelAlgebraicSetup.positiveNormOneMap_val,
      haEq', hxVal, map_mul, mul_assoc]
  have hMass := hFold a haCh u₁ ⟨u, hu, rfl⟩ x₁ hcomm n hxn hxinv f hf hfInv
  have hSq : ‖ψ (ι z.val * g')‖ₑ ^ 2 ≤
      (A₀ : ℝ≥0∞) * (B * (c : ℝ≥0∞) ^ (n + n) *
        (siegelModulusNN (i := (low).i) (ν := (low).ν) (j := j) a : ℝ≥0∞) * mass) :=
    (hLoc z g' hg').trans (mul_le_mul_right hMass _)
  have htop : (A₀ : ℝ≥0∞) * (B * (c : ℝ≥0∞) ^ (n + n) *
        (siegelModulusNN (i := (low).i) (ν := (low).ν) (j := j) a : ℝ≥0∞) * mass) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top c))) ENNReal.coe_ne_top) hmass.ne)
  have hreal := ENNReal.toReal_mono htop hSq
  rw [ENNReal.toReal_pow, toReal_enorm] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, coe_siegelModulusNN] at hreal
  have hLocal : ‖ψ (ι z.val * g')‖ ≤ Real.sqrt C₀ * cR ^ n * Real.sqrt (δ a) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₀, Real.sq_sqrt hδa]
    change ‖ψ (ι z.val * g')‖ ^ 2 ≤
      ((A₀ : ℝ) * B.toReal * mass.toReal) * ((c : ℝ) ^ n) ^ 2 * δ a
    convert hreal using 1
    rw [pow_add]
    ring
  have hexp : cR ^ n ≤ Real.exp (2 * Real.log cR) * Real.exp (C * Real.log cR * logSize x) := calc
    cR ^ n = Real.exp ((n : ℝ) * Real.log cR) := by rw [Real.exp_nat_mul, Real.exp_log hcR]
    _ ≤ Real.exp ((C * logSize x + 2) * Real.log cR) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hlog)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = ‖ψ (ι z.val * g')‖ := congrArg (fun w : A => ‖ψ w‖) hpoint.symm
    _ ≤ Real.sqrt C₀ * cR ^ n * Real.sqrt (δ a) := hLocal
    _ ≤ Real.sqrt C₀ * (Real.exp (2 * Real.log cR) * Real.exp (C * Real.log cR * logSize x)) *
        Real.sqrt (δ a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by
      change Real.sqrt C₀ * (Real.exp (2 * Real.log cR) * Real.exp (C * Real.log cR * logSize x)) *
        Real.sqrt (δ a) = Real.sqrt C₀ * Real.exp (2 * Real.log cR) * ‖(𝓕).halfModulus R xb.val‖ *
          Real.exp (C * Real.log cR * logSize x)
      rw [hhalf]
      ring

end ArthurTruncation

end Langlands.Global
