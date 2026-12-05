import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningIntegral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningReduction

/-! # Proof of the reduction of the regularized weak intertwining expansion -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open DynamicCommonLeviComposition
open private modulusParameter oppositeCoefficient oppositeIndex oppositeLift oppositeParabolic
  comparedOppositeValue regularizedWeakIntertwiningFiber compactOperatorIdentityEval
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

section Semidirect

variable {Γ : Type*} [Group Γ]

/-- Two semidirect decompositions with smaller Levi and radical in the second have the same
Levi projection at a common point. -/
theorem coe_projection_congr {P₁ M₁ U₁ P₂ M₂ U₂ : Subgroup Γ}
    (h₁ : IsSemidirectDecomposition P₁ M₁ U₁) (h₂ : IsSemidirectDecomposition P₂ M₂ U₂)
    (hM : M₁ ≤ M₂) (hU : U₁ ≤ U₂) (p₁ : P₁) (p₂ : P₂) (hp : (p₁ : Γ) = p₂) :
    ((h₂.projection p₂ : M₂) : Γ) = h₁.projection p₁ := by
  have h := (h₂.projection_eq_iff p₂ ⟨_, hM (h₁.projection p₁).2⟩).mpr
    (by rw [← hp]; exact hU (h₁.projection_inv_mul_mem p₁))
  rw [h]

end Semidirect

section HaarCongr

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Integrals for the source-normalized Haar measure of a closed subgroup depend only on the
compact open subgroup, the closed subgroup and the integrand, not on the proofs or the chosen
Borel measurable structure. -/
theorem integral_subgroupCompactOpenHaar_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K K' : OpenSubgroup Γ} (hKK : K = K') (hK : IsCompact (K : Set Γ))
    (hK' : IsCompact (K' : Set Γ)) {H H' : Subgroup Γ} (hHH : H = H')
    (hH : IsClosed (H : Set Γ)) (hH' : IsClosed (H' : Set Γ))
    {m₁ : MeasurableSpace H} [@BorelSpace H _ m₁] {m₂ : MeasurableSpace H'}
    [@BorelSpace H' _ m₂] (f : Γ → E) :
    ∫ u : H, f u ∂subgroupCompactOpenHaar K hK H hH =
      ∫ u : H', f u ∂subgroupCompactOpenHaar K' hK' H' hH' := by
  subst hKK hHH
  obtain rfl : m₁ = m₂ :=
    (@BorelSpace.measurable_eq H _ m₁ _).trans (@BorelSpace.measurable_eq H _ m₂ _).symm
  rfl

/-- Integrability for the source-normalized Haar measure of a closed subgroup depends only on
the compact open subgroup, the closed subgroup and the integrand. -/
theorem integrable_subgroupCompactOpenHaar_congr {E : Type*} [NormedAddCommGroup E]
    {K K' : OpenSubgroup Γ} (hKK : K = K') (hK : IsCompact (K : Set Γ))
    (hK' : IsCompact (K' : Set Γ)) {H H' : Subgroup Γ} (hHH : H = H')
    (hH : IsClosed (H : Set Γ)) (hH' : IsClosed (H' : Set Γ))
    {m₁ : MeasurableSpace H} [@BorelSpace H _ m₁] {m₂ : MeasurableSpace H'}
    [@BorelSpace H' _ m₂] (f : Γ → E) :
    Integrable (fun u : H => f u) (subgroupCompactOpenHaar K hK H hH) ↔
      Integrable (fun u : H' => f u) (subgroupCompactOpenHaar K' hK' H' hH') := by
  subst hKK hHH
  obtain rfl : m₁ = m₂ :=
    (@BorelSpace.measurable_eq H _ m₁ _).trans (@BorelSpace.measurable_eq H _ m₂ _).symm
  rfl

end HaarCongr

section IntegralFormula

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

local notation "Rad" => DynamicOppositeStandardIntertwining.radical
local notation "Par" => DynamicOppositeStandardIntertwining.parabolic
local notation "Levi" => DynamicOppositeStandardIntertwining.levi

section Modulus

/-- The regularizing parameter, transported to the Levi, is the `ε`-th power of the modulus
of conjugation on the radical. -/
theorem coe_parameterTransport_modulusParameter (χ ψ : Cochar)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) (hG : IsConnectedReductive G) (ε : ℝ)
    (m : Levi χ) :
    ((((DynamicOppositeStandardIntertwining.parameterTransport χ
        (modulusParameter χ ψ hψ hG ε)).val m : ℂˣ)) : ℂ) =
      ((((HaarModulus.closedRestrictCharacter (Rad ψ)
        (DynamicOppositeStandardIntertwining.radical_isClosed ψ) (Levi χ)
        (commonDecomposition χ ψ hψ).levi_le_normalizer m : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ε : ℝ) := by
  rw [DynamicOppositeStandardIntertwining.parameterTransport, unramifiedCharactersHomeomorph_apply]
  change ((realPowerCharacter ((HaarModulus.closedRestrictCharacter (Rad ψ)
      (DynamicOppositeStandardIntertwining.radical_isClosed ψ) (Levi χ)
      (commonDecomposition χ ψ hψ).levi_le_normalizer).comp
      (DynamicOppositeStandardIntertwining.parameterHomeomorph χ).toMulEquiv.toMonoidHom) ε
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm m) : ℂˣ) : ℂ) = _
  rw [coe_realPowerCharacter]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [show (DynamicOppositeStandardIntertwining.parameterHomeomorph χ).toMulEquiv
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm m) = m from
    (DynamicOppositeStandardIntertwining.parameterHomeomorph χ).apply_symm_apply m]

/-- **The regularizing factor at an Iwasawa point.** Let the parabolic and radical of `ψ` be
those of `θ`, and the Levi of `χ` that of `θ`. For a factorization of `G(F)` along the parabolic
of `θ` and a compact open subgroup `K`, the `ε`-th power of the Iwasawa modulus at `p k`, with
`p` in the parabolic of `ψ` and `k ∈ K`, is the transported regularizing parameter at the Levi
projection of `p`. -/
theorem iwasawaModulus_rpow_eq_parameterTransport (χ ψ θ : Cochar)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) (hG : IsConnectedReductive G) (ε : ℝ)
    (hPar : Par ψ = Par θ) (hRad : Rad ψ = Rad θ) (hLevi : Levi χ = Levi θ)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hFactor : ∀ g : rationalPoints G, ∃ p : Par θ, ∃ k : K,
      g = (p : rationalPoints G) * (k : rationalPoints G))
    (p : Par ψ) (k : K) :
    (((RationalDynamicSource.iwasawaModulus θ K hFactor
        ((p : rationalPoints G) * (k : rationalPoints G)) ^ ε : ℝ)) : ℂ) =
      ((((DynamicOppositeStandardIntertwining.parameterTransport χ
        (modulusParameter χ ψ hψ hG ε)).val
          ((commonDecomposition χ ψ hψ).projection p) : ℂˣ)) : ℂ) := by
  rw [coe_parameterTransport_modulusParameter]
  refine congrArg (fun x : ℝ => ((x ^ ε : ℝ) : ℂ)) ?_
  have hpθ : (p : rationalPoints G) ∈ Par θ := by rw [← hPar]; exact p.2
  have hw := HarishChandraSchwartz.iwasawaWeight_mul
    (hPK := sourceIwasawaPair K hFactor)
    (sourceIwasawaCharacter_compact (dynamic_isSemidirectDecomposition θ (Over.mk (𝟙 _)))
      (continuous_dynamic_projection F G θ) (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints θ) K
      (isClosed_dynamic_parabolic F G θ) hK) hpθ k.2
  have hsq := sourceIwasawaModulus_eq_weight_sq
    (dynamic_isSemidirectDecomposition θ (Over.mk (𝟙 _)))
    (continuous_dynamic_projection F G θ) (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints θ) K hFactor
    (isClosed_dynamic_parabolic F G θ) hK ((p : rationalPoints G) * (k : rationalPoints G))
  refine (hsq : RationalDynamicSource.iwasawaModulus θ K hFactor _ = _).trans ?_
  rw [hw, ← NNReal.coe_pow, NNReal.sq_sqrt, MonoidHom.comp_apply]
  exact congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ))
    (Langlands.Jacquet.closedRestrictCharacter_congr hRad.symm _ _ _ _
      (coe_projection_congr (commonDecomposition χ ψ hψ)
        (dynamic_isSemidirectDecomposition θ (Over.mk (𝟙 _))) hLevi.le hRad.le p ⟨p, hpθ⟩ rfl))

end Modulus


attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv twistObject)

section WeylFiber

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}

open ActualCommonLeviV3 ActualConjugateLeviV3

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "qbar" => oppositeIndex r'
set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "Kd" => (d t.1).compact
set_option hygiene false in
local notation "g" => (compactPoint (C.centralizer_le t.1) Kd n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "Bg" =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "zg" => unitaryParameter χg (unitaryConjugateParameter (r).hom g 1)

/-- **One Weyl summand of (9).** Let `(d t).compact = K`, let `q` have the literal Levi of
`t`, and assume the full-domain statement. For every `ε > 0`, the product of the `ε`-th power
of the opposite Iwasawa modulus with the Weyl summand `weakIntertwiningSummandFiber` is
integrable on the radical of `q` for its source-normalized Haar measure, and its integral is the
density-free regularized weak intertwining coefficient of the summand. -/
theorem integral_weakIntertwiningSummandFiber (hB : CommonLeviRegularizedFullDomainStatement C)
    (hq : q.levi = t.1.levi) (n : C.Lift t q) (A : Representatives a ha mu t)
    (hi : IsMaximalSplitTorus i) (v : Sections t) (m : levi q) {ε : ℝ} (hε : 0 < ε)
    {K : OpenSubgroup (rationalPoints G)} (hKd : (d t.1).compact = K)
    (hK : IsCompact (K : Set (rationalPoints G)))
    (hFactor : OppositeIwasawaFactorization (C.presentation q) K) :
    Integrable (fun u : radical q =>
        ((oppositeIwasawaModulus (C.presentation q) K hFactor (u : rationalPoints G) ^ ε : ℝ) : ℂ) *
          weakIntertwiningSummandFiber C n A hi v m (u : rationalPoints G))
      (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)) ∧
    ∫ u, ((oppositeIwasawaModulus (C.presentation q) K hFactor (u : rationalPoints G) ^ ε : ℝ) :
          ℂ) * weakIntertwiningSummandFiber C n A hi v m (u : rationalPoints G)
        ∂subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q) =
      regularizedWeakIntertwiningFiber C n A hi v m ε := by
  subst hKd
  classical
  let P' : ParabolicPresentation χg Kd :=
    WeylComparison.targetParabolic r r' (d t.1) (d q) (C.centralizer_le t.1)
      n (C.sameCompact t.1 q)
  have hδ := squaredModulus_of_centralSplitTorusCharacter χg i (rbar).cocharacter
    (oppositeParabolic C n).centralizer_eq (r').cocharacter P'.centralizer_eq
    centralSplitTorusCharacter hG hi
  let mχ : DynamicOppositeStandardIntertwining.levi χg := ⟨m.val, by
    change m.val ∈ (Dynamic.centralizer χg).rationalPointSubgroup
    rw [← ((r').levi_eq.symm.trans P'.centralizer_eq)]
    exact m.property⟩
  have hPar : Par (rbar).hom = Par (Dynamic.inverseCocharacter (r').hom) := by
    change (Dynamic.parabolic (rbar).hom).carrier _ =
      (Dynamic.parabolic (Dynamic.inverseCocharacter (r').hom)).carrier _
    rw [(rbar).parabolic_eq]
    change (Dynamic.parabolic (CommGroupScheme.groupHom (-(r').cocharacter) ≫ i)).carrier _ = _
    rw [groupHom_neg_cocharacter_comp]
  have hRad : Rad (rbar).hom = Rad (Dynamic.inverseCocharacter (r').hom) := by
    change (Dynamic.unipotent (rbar).hom).carrier _ =
      (Dynamic.unipotent (Dynamic.inverseCocharacter (r').hom)).carrier _
    rw [(rbar).radical_eq]
    change (Dynamic.unipotent (CommGroupScheme.groupHom (-(r').cocharacter) ≫ i)).carrier _ = _
    rw [groupHom_neg_cocharacter_comp]
  have hLevi : Levi χg = Levi (Dynamic.inverseCocharacter (r').hom) := by
    change (Dynamic.centralizer χg).carrier _ =
      (Dynamic.centralizer (Dynamic.inverseCocharacter (r').hom)).carrier _
    rw [Dynamic.centralizer_inverseCocharacter,
      ← (P'.centralizer_eq : Dynamic.centralizer (r').hom = Dynamic.centralizer χg)]
    rfl
  have hbot : Rad (rbar).hom ⊓ Rad (r').hom = ⊥ := by
    rw [hRad, inf_comm]
    exact DynamicOppositeStandardIntertwining.radical_inf_oppositeRadical (r').hom
  have hδε : ∀ (u : Rad (r').hom) (p : Par (rbar).hom) (k : Kd),
      (u : rationalPoints G) = (p : rationalPoints G) * (k : rationalPoints G) →
      ((oppositeIwasawaModulus (C.presentation q) Kd hFactor (u : rationalPoints G) ^ ε : ℝ) :
          ℂ) =
        ((((DynamicOppositeStandardIntertwining.parameterTransport χg
          (modulusParameter χg (rbar).hom (oppositeParabolic C n).centralizer_eq hG ε)).val
            ((commonDecomposition χg (rbar).hom (oppositeParabolic C n).centralizer_eq).projection
              p) : ℂˣ)) : ℂ) := by
    intro u p k hu
    rw [hu]
    exact iwasawaModulus_rpow_eq_parameterTransport χg (rbar).hom
      (Dynamic.inverseCocharacter (r').hom) (oppositeParabolic C n).centralizer_eq hG ε hPar hRad
      hLevi Kd (d t.1).isCompact hFactor p k
  obtain ⟨hint, heq⟩ := integral_oppositeIntegrand χg hG Kd (d t.1).isCompact
    (oppositeParabolic C n) P' hδ Bg zg
    (modulusParameter χg (rbar).hom (oppositeParabolic C n).centralizer_eq hG ε)
    (hB t q hq n A ε hε) hbot
    (fun u => ((oppositeIwasawaModulus (C.presentation q) Kd hFactor (u : rationalPoints G) ^ ε :
      ℝ) : ℂ)) hδε (comparedOppositeValue C n A v) mχ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : rationalPoints G → ℂ, Φ = fun x =>
      (SourceConstants.gammaReal r Kd (d t.1).isCompact : ℂ)⁻¹ *
        (((oppositeIwasawaModulus (C.presentation q) Kd hFactor x ^ ε : ℝ) : ℂ) *
          oppositeIntegrand χg hG Kd (d t.1).isCompact (oppositeParabolic C n) P' hδ Bg zg
            (comparedOppositeValue C n A v) mχ x) := ⟨_, rfl⟩
  have hpt : ∀ x : rationalPoints G,
      ((oppositeIwasawaModulus (C.presentation q) Kd hFactor x ^ ε : ℝ) : ℂ) *
        weakIntertwiningSummandFiber C n A hi v m x = Φ x := by
    intro x
    rw [hΦ]
    change _ * ((SourceConstants.gammaReal r Kd (d t.1).isCompact : ℂ)⁻¹ *
      oppositeIntegrand χg hG Kd (d t.1).isCompact (oppositeParabolic C n) P' hδ Bg zg
        (comparedOppositeValue C n A v) mχ x) = _
    ring
  have hrad : radical q = Rad (r').hom := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← (r').radical_eq]
  simp only [hpt]
  rw [integrable_subgroupCompactOpenHaar_congr rfl _ (d t.1).isCompact hrad _
      (DynamicOppositeStandardIntertwining.radical_isClosed (r').hom) Φ,
    integral_subgroupCompactOpenHaar_congr rfl _ (d t.1).isCompact hrad _
      (DynamicOppositeStandardIntertwining.radical_isClosed (r').hom) Φ, hΦ]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact congrArg (HMul.hMul _) heq

end WeylFiber

end IntegralFormula

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Reduction of Waldspurger VI.4.1(ii), (9), to (6) and IV.2.1.** The pointwise Weyl
expansion of the weak term and the convergence of the standard intertwining integral at the
regularized parameter imply the intertwining expansion of the regularized weak inner integral. -/
theorem commonLeviRegularizedWeakIntertwiningReduction :
    CommonLeviRegularizedWeakIntertwiningReductionStatement C hindex Q hK hPK ρ hi := by
  intro hA hB hν hρ hvert hsrc hhaar hmem τ hτ t q hq hnorm W lift hlift hFactor v m
  filter_upwards [hA hν hρ hvert hsrc hhaar hmem τ hτ t q hq hnorm lift hlift v m]
    with ω hω ε hε
  have hs := fun w => integral_weakIntertwiningSummandFiber C hB hq (lift w)
    (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) hi v m hε
    (hsrc.2.1 t.1) hK hFactor
  obtain ⟨dens, hdens⟩ : ∃ c : ℂ,
      c = GlobalForm.componentDensity hG a ha mu C.presentation Q t ω := ⟨_, rfl⟩
  unfold commonLeviRegularizedWeakInner semistandardWeylConjugacySum
  simp only [commonLeviRegularizedWeakIntegrand, hω, ← hdens]
  unfold semistandardWeylConjugacySum
  simp only [Finset.mul_sum, mul_left_comm _ dens]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul]
    exact congrArg (HMul.hMul dens) (hs w).2
  · intro w _
    exact (hs w).1.const_mul dens

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
