import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRepresentativeLimit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeIwasawaWeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralSubgroupSquareIntegrabilityTransfer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralFiniteIndexCoefficientBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCentralFiberAdapter
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviTempered
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientRapidDecay
import Langlands.Representation.Plancherel.DynamicCommonLeviMeasureScaling
import Langlands.Representation.Plancherel.StandardIntertwiningScalarBounds
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Convergence at the regularized parameter of the opposite intertwining integral -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open DynamicCommonLeviComposition StandardIntertwining OppositeIntertwiningHermitianAdjunction
open DynamicOppositeStandardIntertwining (normCharacters leviNormCharacters parameterTransport
  parameterHomeomorph radical_isClosed radicalHaar radical_inf_oppositeRadical levi_isClosed)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualCommonLeviV3 ActualConjugateLeviV3
open private modulusParameter oppositeIndex oppositeParabolic
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

local notation "DynamicLevi" => DynamicOppositeStandardIntertwining.levi
local notation "DynamicRadical" => DynamicOppositeStandardIntertwining.radical
local notation "DynamicParabolic" => DynamicOppositeStandardIntertwining.parabolic

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_closed_matrixRepresentation :
    ∃ (N : ℕ) (_ : Nonempty (Fin N)) (ρ : MatrixRepresentation G (Fin N)),
      IsClosedSubgroup ρ := by
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  cases N with
  | succ N => exact ⟨N + 1, ⟨⟨0, Nat.succ_pos N⟩⟩, ρ, hρ⟩
  | zero =>
    let : IsClosedImmersion ρ.hom.hom.left := hρ
    let : Mono ρ.hom.hom := Over.mono_of_mono_left _
    have hleft : toUnit G.X ≫ η[G.X] = 𝟙 G.X :=
      ρ.pointMatrix_injective G.X (Subsingleton.elim _ _)
    let : IsIso (toUnit G.X) := ⟨⟨η[G.X], hleft, toUnit_unique _ _⟩⟩
    have : IsIso ((Over.forget (Spec (CommRingCat.of F))).map (toUnit G.X)) := inferInstance
    let : IsIso (toUnit G.X).left := this
    let H := GeneralLinear.groupScheme (Fin 1) (CommRingCat.of F)
    let : IsClosedImmersion η[H.X].left := unit_isClosedImmersion_of_subsingleton H
    refine ⟨1, ⟨⟨0, Nat.zero_lt_one⟩⟩, MatrixRepresentation.trivial G (Fin 1), ?_⟩
    change IsClosedImmersion ((toUnit G.X).left ≫ η[H.X].left)
    infer_instance

private theorem hasXiBoundedCoefficients_of_normalization
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S}
    {q : SemistandardSpectralIndex i} {K : OpenSubgroup (rationalPoints G)}
    (s : SemistandardLeviCompactTrace q K ν) {N : ℕ} [Nonempty (Fin N)]
    (ρ : MatrixRepresentation G (Fin N)) {χ : Cochar}
    {A : SmoothRep.{0, u, uV} ℂ (DynamicLevi χ)} (D : LeviNormalization χ A)
    (e : levi q ≃ₜ* DynamicLevi χ) :
    HasXiBoundedCoefficients (fun m => s.model.literalXi s.isCompact s.iwasawa (e.symm m))
      A.representation := by
  let M := s.model.scheme
  let : IsAffineHom M.X.hom := s.model.reductive.isAffineHom
  let : LocallyOfFiniteType M.X.hom := by
    let := s.model.reductive.smooth
    infer_instance
  let : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  let b := s.model.pointHomeomorph.trans e
  let π := IrreducibleAdmissibleRep.pullback b ⟨A, D.irreducible, D.squareIntegrable.1⟩
  let C := D.center.comap b.toMonoidHom
  let : MeasurableSpace (rationalPoints M ⧸ C) := borel _
  let : BorelSpace (rationalPoints M ⧸ C) := ⟨rfl⟩
  let μC := centralSubgroupPullbackMeasure b D.center D.quotientMeasure
  have hC := centralSubgroup_comap_le_center b D.center D.central
  have hsqC : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μC :=
    isSquareIntegrableModCentralSubgroup_pullback b D.center D.quotientMeasure D.central
      A.representation D.squareIntegrable
  obtain ⟨Z, a, ha⟩ := exists_isSplitComponent M
  let : (rationalPoints.map a).range.Normal :=
    Subgroup.normal_of_le_center ha.isCentralSplitTorus.isCentral.range_le_center
  let : MeasurableSpace (rationalPoints M ⧸ (rationalPoints.map a).range) := borel _
  let : BorelSpace (rationalPoints M ⧸ (rationalPoints.map a).range) := ⟨rfl⟩
  let μA : Measure (rationalPoints M ⧸ (rationalPoints.map a).range) := Measure.haar
  let : μA.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (rationalPoints M ⧸
    (rationalPoints.map a).range)).IsHaarMeasure
  have hsqA := isSquareIntegrable_splitComponent_of_centralSubgroup s.model.reductive a ha π
    C hC μC hsqC μA
  have hiM := isMaximalSplitTorus_semistandardLeviSplitTorus q s.model.represents s.model.closed hi
  obtain ⟨L, hL, _, _, hbasis, hcover, _⟩ :=
    hasSpecialPacketCompact hiM ν s.model.reductive s.generic
  have hBound := hasXiBoundedCoefficients_of_rationalSquareIntegrable s.compact.isOpen
    s.isCompact s.iwasawa s.model.reductive hiM s.generic hL hbasis hcover
    (ρ.restrict s.model.inclusion) ha
    (finiteIndex_splitValuationImage_of_isSplitComponent s.model.reductive a ha) μA π.obj hsqA
  apply (hasXiBoundedCoefficients_comp_continuousMulEquiv_iff _ A.representation b).mp
  have hXi : (fun m => s.model.literalXi s.isCompact s.iwasawa (e.symm m)) ∘ b =
      rationalXi s.isCompact s.iwasawa := by
    funext x
    change s.model.literalXi s.isCompact s.iwasawa (e.symm (e (s.model.pointHomeomorph x))) = _
    rw [e.symm_apply_apply, s.model.literalXi_pointHomeomorph]
  rw [hXi]
  exact hBound

section Convergence

variable (χ ψ : Cochar) (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)

local notation "decomp" => commonDecomposition χ ψ hψ
set_option quotPrecheck false in
local notation "δ" => HaarModulus.closedRestrictCharacter (DynamicRadical ψ) (radical_isClosed ψ)
  (DynamicLevi χ) (commonDecomposition χ ψ hψ).levi_le_normalizer

private theorem norm_regularizedParameter (hG : IsConnectedReductive G)
    (z : unitaryUnramifiedCharacters (normCharacters χ)) (ε : ℝ) (m : DynamicLevi χ) :
    ‖((parameterTransport χ (unitaryParameter χ z * modulusParameter χ ψ hψ hG ε)).val m : ℂ)‖ =
      ((δ m : ℝ≥0) : ℝ) ^ ε := by
  have hval : ((parameterTransport χ (modulusParameter χ ψ hψ hG ε)).val m : ℂ) =
      ((((δ m : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) := by
    change (realPowerCharacter ((δ).comp (parameterHomeomorph χ).toMonoidHom) ε
      ((parameterHomeomorph χ).symm m) : ℂ) = _
    rw [coe_realPowerCharacter, MonoidHom.comp_apply, show
      (parameterHomeomorph χ).toMonoidHom ((parameterHomeomorph χ).symm m) = m from
      (parameterHomeomorph χ).apply_symm_apply m]
  rw [map_mul]
  change ‖((parameterTransport χ (unitaryParameter χ z)).val m : ℂ) *
    ((parameterTransport χ (modulusParameter χ ψ hψ hG ε)).val m : ℂ)‖ = _
  rw [norm_mul, unitary_parameter_norm, one_mul, hval, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]

variable (ψ' : Cochar)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

private theorem measurePreserving_pairQuotientChart
    (hbot : DynamicRadical ψ ⊓ DynamicRadical ψ' = ⊥) :
    MeasurePreserving (trivialQuotientChart ((DynamicRadical ψ).subgroupOf (DynamicRadical ψ'))
      (subgroupOf_eq_one hbot)) (radicalHaar ψ' K hK) (pairQuotientMeasure K hK ψ ψ') := by
  let : LocallyCompactSpace (DynamicRadical ψ') := (radical_isClosed ψ').locallyCompactSpace
  let : SecondCountableTopology (DynamicRadical ψ') := TopologicalSpace.Subtype.secondCountableTopology _
  have hmass : pairIntersectionHaar K hK ψ ψ' Set.univ = 1 :=
    sourceIntersectionHaar_univ K hK _ _ _ _ hbot
  let : IsFiniteMeasure (pairIntersectionHaar K hK ψ ψ') := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  exact measurePreserving_trivialQuotientChart _ (subgroupOf_eq_one hbot)
    ((radical_isClosed ψ).preimage continuous_subtype_val) hmass
    (pairQuotientMeasure_isCompatible K hK ψ ψ')

private theorem regularizedParameter_mem_pairFullDomain
    (hi : IsMaximalSplitTorus i) {q : SemistandardSpectralIndex i}
    (r : CocharacterPresentation hG q)
    (hψ' : Dynamic.centralizer r.hom = Dynamic.centralizer χ)
    (hU : DynamicRadical ψ = DynamicOppositeStandardIntertwining.oppositeRadical r.hom)
    (hsq : SquaredModulusCompatibility decomp (radical_isClosed ψ)
      (commonDecomposition χ r.hom hψ') (radical_isClosed r.hom))
    {A : SmoothRep.{0, u, uV} ℂ (DynamicLevi χ)} (D : LeviNormalization χ A)
    (z : unitaryUnramifiedCharacters (normCharacters χ)) {ε : ℝ} (hε : 0 < ε) :
    unitaryParameter χ z * modulusParameter χ ψ hψ hG ε ∈
      pairFullDomainRegion χ K hK ψ hψ r.hom A := by
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨L, hL, hLv, hProducts, _, _, _⟩ := hasSpecialPacketCompact hi ν hG hν
  rw [← pairFullDomainRegion_changeCompact K L hK hL ψ r.hom χ hψ A]
  obtain ⟨N, hN, ρ, hρ⟩ := exists_closed_matrixRepresentation (G := G)
  let : Nonempty (Fin N) := hN
  let s := semistandardLeviCompactTrace hi ν hG hν L hLv q
  let e : levi q ≃ₜ* DynamicLevi χ :=
    RepresentedParabolic.subgroupCongrContinuous
      (congrArg (fun M : SubgroupFunctor G => M.carrier (Over.mk (𝟙 _)))
        (r.levi_eq.symm.trans hψ'))
  let Ξ (m : DynamicLevi χ) := s.model.literalXi s.isCompact s.iwasawa (e.symm m)
  have hΞ (m : DynamicLevi χ) : 0 ≤ Ξ m := by
    let : IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
    let : LocallyOfFiniteType s.model.scheme.X.hom := by
      let := s.model.reductive.smooth
      infer_instance
    exact (rationalXi_pos s.compact.isOpen s.isCompact s.iwasawa
      (s.model.pointHomeomorph.symm (e.symm m))).le
  have hCoeffA : HasXiBoundedCoefficients Ξ A.representation :=
    hasXiBoundedCoefficients_of_normalization hi s ρ D e
  let wreg := parameterTransport χ (unitaryParameter χ z * modulusParameter χ ψ hψ hG ε)
  let hwreg := unramifiedCharacter_isOpen_ker (leviNormCharacters χ) wreg
  let B := A.twist wreg.val.toMonoidHom hwreg
  have hB : B.IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff wreg.val.toMonoidHom hwreg A).mpr D.squareIntegrable.1
  let ξ (m : DynamicLevi χ) := ((δ m : ℝ≥0) : ℝ) ^ ε * Ξ m
  have hξ (m : DynamicLevi χ) : 0 ≤ ξ m :=
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (hΞ m)
  have hCoeffB : HasXiBoundedCoefficients ξ B.representation := by
    intro v ℓ
    let ℓ₀ := smoothContragredientTwistEquiv wreg.val.toMonoidHom A.representation hwreg ℓ
    obtain ⟨C, hC, hCbound⟩ := hCoeffA v ℓ₀
    refine ⟨C, hC, fun m => ?_⟩
    change ‖ℓ₀.val ((wreg.val m : ℂ) • A.representation m v)‖ ≤ C * ξ m
    rw [map_smul, norm_smul, norm_regularizedParameter χ ψ hψ hG z ε m]
    exact (mul_le_mul_of_nonneg_left (hCbound m) (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
      |>.trans_eq (by dsimp only [ξ]; ring)
  let μq := pairQuotientMeasure L hL ψ r.hom
  change domain decomp (radical_isClosed ψ) (DynamicRadical r.hom) B μq = ⊤
  rw [← scalarDomain_eq_domain decomp (radical_isClosed ψ) _ B μq
    (commonDecomposition χ r.hom hψ') (radical_isClosed r.hom)
    (radicalHaar r.hom L hL) (pairIntersectionHaar L hL ψ r.hom)
    (pairQuotientMeasure_isCompatible L hL ψ r.hom) (levi_isClosed χ) hB hsq]
  apply (scalarDomain_eq_top_iff_integrable_at_one decomp (radical_isClosed ψ) _ B μq).mpr
  intro f ℓ
  have hbot : DynamicRadical ψ ⊓ DynamicRadical r.hom = ⊥ := by
    rw [hU, inf_comm, radical_inf_oppositeRadical]
  let eU : radical q ≃ₜ* DynamicRadical r.hom :=
    RepresentedParabolic.subgroupCongrContinuous
      (congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) r.radical_eq.symm)
  let μU := subgroupCompactOpenHaar L hL (radical q) (isClosed_radical q)
  have hμU : MeasurePreserving eU μU (radicalHaar r.hom L hL) :=
    measurePreserving_compactOpenHaarAlong L hL (radical q).subtype
      (isClosed_radical q).isClosedEmbedding_subtypeVal (DynamicRadical r.hom).subtype
      (radical_isClosed r.hom).isClosedEmbedding_subtypeVal eU (fun _ => rfl)
  let chart := eU.toHomeomorph.trans
    (trivialQuotientChart ((DynamicRadical ψ).subgroupOf (DynamicRadical r.hom))
      (subgroupOf_eq_one hbot))
  have hChart : MeasurePreserving chart μU μq :=
    (measurePreserving_pairQuotientChart ψ r.hom L hL hbot).comp hμU
  apply (hChart.integrable_comp_emb chart.measurableEmbedding).mp
  have hMeas :=
    (scalarIntegrand_aestronglyMeasurable decomp (radical_isClosed ψ) _ B μq 1 f ℓ)
      |>.comp_measurePreserving hChart
  obtain ⟨C, hC, hBound⟩ :=
    scalarIntegrand_bound decomp (radical_isClosed ψ) _ B L hL ξ hξ hCoeffB f ℓ
  obtain ⟨a, ha⟩ := oppositeIwasawaLeviWeightIntegrability hG ν hL ρ hi hν hρ hLv q r s
  obtain ⟨w, hw, hWeight⟩ := ha 1
  obtain ⟨C₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hCompare⟩ :=
    oppositeIwasawa_modulusHeightComparison hi hν hρ hLv r
  let d := C₁ / C₃ * C₂
  have hd : 0 < d := mul_pos (div_pos hC₁ hC₃) hC₂
  obtain ⟨E, hE, hExp⟩ := exists_exp_neg_le_rpow (mul_pos hε hd) a
  let H := Real.exp (ε * C₀) * E
  have hH : 0 ≤ H := mul_nonneg (Real.exp_nonneg _) hE
  refine (hw.const_mul (C * H)).mono' hMeas (ae_of_all _ fun u => ?_)
  obtain ⟨p, hp, k, hk, hpk⟩ :=
    isIwasawaPair_of_pointProductEqualities (hProducts.2.1 ψ) (u : rationalPoints G)
  let p' : DynamicParabolic ψ := ⟨p, hp⟩
  let m := (decomp).projection p'
  let x := e.symm m
  let n := (m : rationalPoints G)⁻¹ * p
  have hn : n ∈ DynamicOppositeStandardIntertwining.oppositeRadical r.hom :=
    hU.le ((decomp).projection_inv_mul_mem p')
  have hfac : (x : rationalPoints G) * n * k = u := by
    change (m : rationalPoints G) * ((m : rationalPoints G)⁻¹ * p) * k = u
    rw [mul_inv_cancel_left, ← hpk]
  let x' : Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom) :=
    ⟨(x : rationalPoints G), levi_le_oppositeDynamicLevi r x.2⟩
  have hδeq : δ m = Jacquet.dynamicParabolicModulus (Dynamic.inverseCocharacter r.hom) x' :=
    Jacquet.closedRestrictCharacter_congr hU _ _ (decomp).levi_le_normalizer
      (Jacquet.dynamicLeviPoints_le_normalizer_radical (Dynamic.inverseCocharacter r.hom)) rfl
  have hHalf :
      (HaarModulus.closedHalfCharacter (DynamicRadical ψ) (radical_isClosed ψ)
        (DynamicLevi χ) (decomp).levi_le_normalizer m : ℂ) =
        Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom) x' := by
    simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
      Jacquet.positiveHalfCharacter_apply, Jacquet.dynamicHalfModulus, hδeq]
  have hCmp := hCompare u x n k hn hk hfac
  dsimp only at hCmp
  rw [← hδeq] at hCmp
  let σ := rationalHeight (F := F) ρ
  have hLog : d * σ x ≤ C₀ - Real.log ((δ m : ℝ≥0) : ℝ) := calc
    _ ≤ d * (1 + σ x) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = (C₁ / C₃) * (C₂ * (1 + σ x)) := by dsimp only [d]; ring
    _ ≤ (C₁ / C₃) * (C₃ * (1 + σ u)) :=
      mul_le_mul_of_nonneg_left hCmp.2.2 (div_nonneg hC₁.le hC₃.le)
    _ = C₁ * (1 + σ u) := by field_simp
    _ ≤ _ := hCmp.1
  have hδpos : 0 < ((δ m : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hDamp : ((δ m : ℝ≥0) : ℝ) ^ ε ≤ H * (1 + σ x) ^ (-a) := by
    have h := mul_le_mul_of_nonneg_right hLog hε.le
    have h' : Real.log ((δ m : ℝ≥0) : ℝ) * ε ≤ ε * C₀ + -(ε * d * σ x) := by
      linarith
    calc
      _ = Real.exp (Real.log ((δ m : ℝ≥0) : ℝ) * ε) := Real.rpow_def_of_pos hδpos _
      _ ≤ Real.exp (ε * C₀ + -(ε * d * σ x)) := Real.exp_le_exp.mpr h'
      _ = Real.exp (ε * C₀) * Real.exp (-(ε * d * σ x)) := Real.exp_add _ _
      _ ≤ Real.exp (ε * C₀) * (E * (1 + σ x) ^ (-a)) :=
        mul_le_mul_of_nonneg_left (hExp _ (rationalHeight_nonneg ρ (x : rationalPoints G)))
          (Real.exp_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hb := hBound 1 (eU u) p' ⟨k, hk⟩ (by rw [mul_one]; exact hpk)
  change ‖ℓ.val (StandardIntertwining.integrand decomp (radical_isClosed ψ) _ B 1 f
    (Quotient.mk _ (eU u)))‖ ≤ (C * H) * w u
  change _ ≤ C * (‖(HaarModulus.closedHalfCharacter (DynamicRadical ψ) (radical_isClosed ψ)
    (DynamicLevi χ) (decomp).levi_le_normalizer m : ℂ)‖ * ξ m) at hb
  rw [hHalf] at hb
  let b := ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom) x'‖
  have hw' : b * Ξ m * (1 + σ x) ^ (-a) ≤ w u := by
    simpa only [one_mul] using hWeight u x n k hn hk hfac
  calc
    _ ≤ C * (b * ξ m) := hb
    _ = C * (b * Ξ m) * (((δ m : ℝ≥0) : ℝ) ^ ε) := by dsimp only [ξ]; ring
    _ ≤ C * (b * Ξ m) * (H * (1 + σ x) ^ (-a)) :=
      mul_le_mul_of_nonneg_left hDamp (mul_nonneg hC.le (mul_nonneg (norm_nonneg _) (hΞ m)))
    _ = (C * H) * (b * Ξ m * (1 + σ x) ^ (-a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw' (mul_nonneg hC.le hH)

end Convergence

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

/-- Every positive opposite-modulus shift of the conjugated unitary parameter lies
in the full domain of the standard intertwining integral. -/
theorem commonLeviRegularizedFullDomain : CommonLeviRegularizedFullDomainStatement C := by
  intro t q _ n A ε hε
  obtain ⟨hi, _⟩ := (C.sourceNormalization t).1.2
  let r := C.presentation t.1
  let rq := C.presentation q
  let rbar := C.presentation (oppositeIndex rq)
  let K := (d t.1).compact
  let g : rationalPoints G := compactPoint (C.centralizer_le t.1) K n
  let χg := r.hom ≫ (G.innerIso g).hom
  let P := oppositeParabolic C n
  let P' : ParabolicPresentation χg K :=
    WeylComparison.targetParabolic r rq (d t.1) (d q) (C.centralizer_le t.1) n
      (C.sameCompact t.1 q)
  let Dg := conjugateNormalization
    (representativeNormalization (chosenLeviModel t.1) r (base a ha mu t) (C.normalization t) A) g
  have hsq := squaredModulus_of_centralSplitTorusCharacter χg i rbar.cocharacter P.centralizer_eq
    rq.cocharacter P'.centralizer_eq centralSplitTorusCharacter hG hi
  exact regularizedParameter_mem_pairFullDomain χg rbar.hom P.centralizer_eq K (d t.1).isCompact
    hi rq P'.centralizer_eq (oppositeIndex_pointSubgroups C n).2 hsq Dg
    (unitaryConjugateParameter r.hom g 1) hε

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
