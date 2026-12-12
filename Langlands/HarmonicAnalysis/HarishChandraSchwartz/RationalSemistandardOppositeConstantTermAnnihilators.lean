import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitUniformAnnihilators
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardThetaFixed
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeThresholdProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularizationReduction
import Langlands.Representation.Exponents.CasselmanStandardTorusTests
import Langlands.Representation.Jacquet.DynamicNormalizedJacquetCoefficient

/-! # Uniform split annihilators of semistandard opposite constant terms -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.GroupScheme Langlands.Jacquet Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

section Cyclic

variable {M : Type*} [Group M]

private theorem zpowersHom_generator (g : M) :
    zpowersHom M g (Multiplicative.ofAdd (1 : ℤ)) = g := by
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]

private theorem norm_generator_ne_one_of_not_unitary
    {χ : Multiplicative ℤ → ℂ} (h1 : χ 1 = 1) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (hne : χ ∉ unitaryExponents (Multiplicative ℤ)) :
    ‖χ (Multiplicative.ofAdd (1 : ℤ))‖ ≠ 1 := by
  intro h
  apply hne
  intro a
  let ψ := jointCharacter χ h1 hm
  have ha : a = Multiplicative.ofAdd (1 : ℤ) ^ a.toAdd := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  change ‖(ψ a : ℂ)‖ = 1
  rw [ha, map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow]
  change ‖χ (Multiplicative.ofAdd (1 : ℤ))‖ ^ a.toAdd = 1
  rw [h, one_zpow]

end Cyclic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "χq" => Dynamic.inverseCocharacter (C.presentation q).hom
set_option hygiene false in
local notation "cq" => dynamicCocharPoint χq τ

/-- The normalized constant terms in a fixed smooth orbit section have uniform split
annihilators for right translation by the opposite contracting point. -/
def OppositeConstantTermUniformAnnihilatorsStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
    {hG : IsConnectedReductive G}
    {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
    {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))} [∀ p, (mu p).IsHaarMeasure]
    {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] : Prop :=
  IsMaximalSplitTorus i → ∀ (τ : Fˣ), Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i) (Y : Sections t),
    letI := hG.smooth
    let χ := Dynamic.inverseCocharacter (C.presentation q).hom
    HasUniformSplitAnnihilators (zpowersHom _ (dynamicCocharPoint χ τ)) (Multiplicative.ofAdd (1 : ℤ))
      (fun ω : GlobalForm.OrbitPoint a ha mu t => dynamicConstantTerm χ τ
        (C.componentCoefficient t Y ω))

/-- A common Iwahori contraction level gives the fixed dimension bound, and the tempered
Jacquet exponent bound supplies the uniform gap below one. -/
theorem oppositeConstantTermUniformAnnihilators : OppositeConstantTermUniformAnnihilatorsStatement C := by
  classical
  intro hi τ hτ t q Y
  let := hG.smooth
  let m := Model t
  let π := rep t
  let χ := χq
  let M := dynamicLeviPoints χ
  let N := unipotentPoints χ
  let Nbar := unipotentPoints (Dynamic.inverseCocharacter χ)
  let z := cq
  let j := zpowersHom M z
  let a₁ := Multiplicative.ofAdd (1 : ℤ)
  let zc : Subgroup.center M :=
    ⟨z, Subgroup.mem_center_iff.mpr fun x => (dynamicCocharPoint_commute χ τ x).symm.eq⟩
  have hj : j a₁ = z := zpowersHom_generator z
  have hjc (n : Multiplicative ℤ) (x : M) : j n * x = x * j n := by
    change z ^ n.toAdd * x = x * z ^ n.toAdd
    exact ((dynamicCocharPoint_commute χ τ x).zpow_left _).eq
  let qbar := SemistandardSpectralIndex.ofCocharacter (i := i) hG (-(C.presentation q).cocharacter)
  let rbar : CocharacterPresentation hG qbar := ⟨_, rfl⟩
  have hχ : rbar.hom = χ := groupHom_neg_cocharacter_comp (C.presentation q)
  have hM : M = levi qbar := by
    rw [show M = dynamicLeviPoints χ from rfl, ← hχ]
    exact congrArg SubgroupFunctor.rationalPointSubgroup rbar.levi_eq
  have hN : N = radical qbar := by
    rw [show N = unipotentPoints χ from rfl, ← hχ]
    exact congrArg SubgroupFunctor.rationalPointSubgroup rbar.radical_eq
  have hMc : IsClosed (M : Set (rationalPoints G)) := by
    rw [hM]
    exact isClosed_levi qbar
  let ez := Subgroup.centerCongr (MulEquiv.subgroupCongr hM)
  have hzc : ((ez zc : levi qbar) : rationalPoints G) = cocharPoint rbar.hom τ := by
    rw [hχ]
    rfl
  obtain ⟨r₀, hr₀, hspectral⟩ := inducedJacquetTemperedExponentBound hG hi t.1 qbar rbar
    (a t.1) (ha t.1) (mu t.1) π (sq t) τ hτ (ez zc) hzc
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (fun g => by
        obtain ⟨p, k, hg⟩ := (d t.1).factorization g
        exact ⟨p, p.property, k, k.property, hg⟩)
  obtain ⟨H, hH⟩ := componentFirstAction_isSmooth a ha mu d t Y
  have hbasis := hasOppositeIwahoriContractionBasis_cocharPoint χ τ hτ
  obtain ⟨L, hLc, hLH, hL, -⟩ := hbasis (H : Set (rationalPoints G)) H.isOpen H.one_mem
  let LM := L.comap M.subtype continuous_subtype_val
  have hLMc : IsCompact (LM : Set M) := hMc.isClosedEmbedding_subtypeVal.isCompact_preimage hLc
  choose ψ hψ using fun ω : GlobalForm.OrbitPoint a ha mu t =>
    unitaryOrbitTwistRepresentative_surjective m.normCharacters π (center t) (central t) (mu t.1)
      (sq t) ω
  let ψ' := fun ω => unitaryUnramifiedInclusion m.normCharacters (ψ ω)
  let R := fun ω => unitaryOrbitTwistRepresentative m.normCharacters π (ψ ω)
  let I := fun ω => (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
    (R ω).val.obj
  let J := fun ω => (dynamicNormalizedJacquet χ).obj (I ω)
  let W := fun ω => fixedVectors (J ω).representation LM.toSubgroup
  let f : GlobalForm.OrbitPoint a ha mu t → rationalPoints G → ℂ :=
    fun ω => C.componentCoefficient t Y ω
  let fP := fun ω => dynamicConstantTerm χ τ (f ω)
  have hI (ω : GlobalForm.OrbitPoint a ha mu t) : (I ω).IsAdmissible :=
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous _ (R ω).val.property.2
  have hf (ω : GlobalForm.OrbitPoint a ha mu t) : f ω ∈ coefficientFunctionSpace (I ω) := by
    have key := componentCoefficient_mem_coefficientFunctionSpace C t Y (R ω)
    rw [show unitaryOrbitRepresentativeDiscreteSeriesOrbit m.normCharacters π (center t)
      (central t) (mu t.1) (sq t) (R ω) = ω from hψ ω] at key
    exact key
  have hdim := fun ω => finrank_fixed_normalizedJacquet_unramifiedInduction_le
    (decomposition t.1) (isClosed_radical t.1) π.obj (isClosed_parabolic t.1)
    (d t.1).projection_continuous m.normCharacters m.continuous_normCharacters (d t.1).compact
    (d t.1).isCompact (d t.1).factorization π.property.2 N M Nbar
    (isClosed_unipotentPoints χ) hMc (dynamicLeviPoints_le_normalizer_radical χ) L hLc hL (ψ' ω)
  have hfd : ∀ ω, FiniteDimensional ℂ (W ω) := fun ω => (hdim ω).1
  let D := inducedFixedNilpotenceOrder (decomposition t.1) (isClosed_radical t.1) π.obj L
  have hd : ∀ ω, Module.finrank ℂ (W ω) ≤ D := fun ω => (hdim ω).2
  let := hfd
  have hW : ∀ ω n, ∀ v ∈ W ω, (J ω).representation (j n) v ∈ W ω := fun ω n _ hv =>
    apply_mem_fixedVectors_of_central (J ω).representation j hjc LM.toSubgroup n hv
  have hP (ω : GlobalForm.OrbitPoint a ha mu t) : fP ω ∈ coefficientSpaceFrom (J ω).representation (W ω) := by
    refine mem_coefficientSpaceFrom_fixedVectors_of_rightInvariant (J ω) LM hLMc
      (dynamicConstantTerm_mem_coefficientFunctionSpace_normalizedJacquet χ τ hτ (I ω) (hI ω) (hf ω))
      (fun k x => ?_)
    have hright : (fun g => f ω (g * ((k : M) : rationalPoints G))) = f ω := by
      funext g
      change C.componentCoefficient t Y ω (g * ((k : M) : rationalPoints G)) = _
      have h := componentCoefficient_mul_right C t Y ω ((k : M) : rationalPoints G)
      have hfix := hH ⟨((k : M) : rationalPoints G), hLH k.property⟩
      change SourceForm.smoothAction m (d t.1) π (((k : M) : rationalPoints G), 1) Y = Y at hfix
      rw [hfix] at h
      exact (congrFun h g).symm
    have hterm := hasDynamicConstantTerm_componentCoefficient C χ τ hτ t Y ω
    have hmul := dynamicConstantTerm_mul_right χ τ hterm (k : M)
    change dynamicConstantTerm χ τ (fun g => f ω (g * ((k : M) : rationalPoints G))) = _ at hmul
    rw [hright] at hmul
    have hv := HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen N M
      (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ) hMc L hLc
      (p := (k : M)) k.property
    have hhalf : dynamicHalfModulus χ (k : M) = 1 :=
      congrArg (fun c : ℂˣ => (c : ℂ)) hv
    have key := congrFun hmul x
    rw [hhalf, one_mul] at key
    exact key.symm
  apply hasUniformSplitAnnihilators_of_fixedLevel_coefficients
    (fun ω => (J ω).representation) j a₁ W hW D hd fP hP
    (θ := max r₀ 0) (le_max_right _ _) (max_lt hr₀ zero_lt_one)
  intro ω eig heig hnonunitary
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  obtain ⟨n, hn⟩ := mem_jointGenEigenspace.mp hv.2 a₁
  change (((J ω).representation (j a₁) - eig a₁ • 1) ^ n) v = 0 at hn
  rw [hj] at hn
  obtain ⟨φ, hφ, hφz⟩ := exists_centralExponent_of_generalized_eigenvector
    (J ω).representation (isAdmissible_dynamicNormalizedJacquet χ τ hτ (I ω) (hI ω)) zc (eig a₁) n hv0 hn
  let φbar := φ.comp ez.symm.toMonoidHom
  have hφbar : IsCentralExponent (inducedJacquetModule t.1 qbar (R ω).val.obj).representation φbar := by
    apply (RepresentedParabolic.isCentralExponent_normalizedJacquet_congr
      (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ)
      (isClosed_radical qbar) (decomposition qbar).levi_le_normalizer (I ω) hN hM φbar).mp
    have he : φbar.comp ez.toMonoidHom = φ := by
      ext x
      simp only [φbar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [show Subgroup.centerCongr (MulEquiv.subgroupCongr hM) = ez from rfl, he]
    exact hφ
  have hnorm : ‖(φbar (ez zc) : ℂ)‖ = ‖eig a₁‖ := by
    rw [show φbar (ez zc) = φ zc by simp [φbar], hφz]
  have hb := hspectral (R ω) φbar (Or.inl hφbar)
  rw [hnorm] at hb
  have hne := norm_generator_ne_one_of_not_unitary
    (map_one_of_mem_jointGenEigenspace ((J ω).representation.comp j) hv0 hv.2)
    (map_mul_of_mem_jointGenEigenspace ((J ω).representation.comp j) hv0 hv.2) hnonunitary
  exact (hb.2 (lt_of_le_of_ne hb.1 hne)).trans (le_max_left _ _)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
