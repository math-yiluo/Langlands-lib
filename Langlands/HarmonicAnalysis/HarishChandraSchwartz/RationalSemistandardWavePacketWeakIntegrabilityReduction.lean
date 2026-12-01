import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularizationReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalTemperedInduction

/-! # Convergence of the common-Levi weak-term integral from its two inputs

This module proves `CommonLeviWeakIntegrabilityStatement` (the convergence of `X^w` in
Waldspurger's proof of VI.4.1(ii), p. 310) from the two propositions of
`RationalSemistandardWavePacketWeakIntegrabilityInputs`: the rapid decay of the weak-term packet
on the common Levi (VI.3 (5)) and the integrable majorant of the opposite Iwasawa weight on the
radical (Lemma II.4.3).

For `u` in the radical `U'`, write `u = z n k` with `z` in the Levi `M'`, `n` in the opposite
radical `Ū'` and `k ∈ K` (`exists_levi_mul_oppositeRadical_mul`). The constant term along `P̄'`
is invariant under right translation by `Ū'` and the weak part transforms under right
translation by `M'` with the factor `δ_{P̄'}(z)^{1/2}`, so
`e'(u) = δ_{P̄'}(z)^{1/2} ∫_O μ(ω) (E^G_P Y_ω)^w_{P̄'}(m z) dω` with `Y = (k, 1) v`
(`commonLeviWeakIntegrand_eq_of_mul`). Since `v` is smooth and `K` is compact, the translates
`(k, 1) v` with `k ∈ K` form a finite set, so the decay bound holds with one constant for all of
them, and `e'` is dominated by a multiple of the integrable majorant. The integrand `e'` is
invariant under right translation by an open subgroup of `U'`, hence continuous.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

local instance weakIntegrabilityReductionModelAffine {p : SemistandardSpectralIndex i}
    (m : LeviModel p) : IsAffineHom m.scheme.X.hom :=
  m.reductive.isAffineHom

local instance weakIntegrabilityReductionModelFiniteType {p : SemistandardSpectralIndex i}
    (m : LeviModel p) : LocallyOfFiniteType m.scheme.X.hom := by
  let := m.reductive.smooth
  infer_instance

section Levi

variable {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  (r : CocharacterPresentation hG q) (K : OpenSubgroup (rationalPoints G))

/-- **The opposite Iwasawa decomposition.** If `G(F) = P̄' K` with `P̄' = P(χ⁻¹)`, then every
`g` is a product `z n k` with `z` in the literal Levi `M'` of `q`, `n` in the radical
`Ū' = U(χ⁻¹)(F)` of `P̄'` and `k ∈ K`. -/
theorem exists_levi_mul_oppositeRadical_mul (hFactor : OppositeIwasawaFactorization r K)
    (g : rationalPoints G) :
    ∃ z : levi q, ∃ n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
        (Dynamic.inverseCocharacter r.hom),
      ∃ k ∈ K, (z : rationalPoints G) * n * k = g := by
  have hk := sourceIwasawaCoordinates_spec
    (dynamic_isSemidirectDecomposition (Dynamic.inverseCocharacter r.hom)
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (continuous_dynamic_projection F G (Dynamic.inverseCocharacter r.hom)) K hFactor g
  generalize sourceIwasawaCoordinates
    (dynamic_isSemidirectDecomposition (Dynamic.inverseCocharacter r.hom)
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (continuous_dynamic_projection F G (Dynamic.inverseCocharacter r.hom)) K hFactor g = c at hk
  refine ⟨⟨(c.1 : rationalPoints G), oppositeDynamicLevi_le_levi r c.1.2⟩,
    (c.2 : rationalPoints G), c.2.2, _, hk, ?_⟩
  simp only [leviUnipotentMul]
  group

end Levi

variable {hG : IsConnectedReductive G}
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
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

/-- Right translates of orbit coefficients have constant terms along the powers of `χ(τ)`
when `τⁿ → 0`. -/
theorem hasDynamicConstantTerm_componentCoefficient_mul
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta) (Y : Sections t)
    (ω : GlobalForm.OrbitPoint a ha mu t) (n : rationalPoints G) :
    Jacquet.HasDynamicConstantTerm χ τ (fun y => C.componentCoefficient t Y ω (y * n)) := by
  have h := hasDynamicConstantTerm_componentCoefficient C χ τ hτ t ((act t) (n, 1) Y) ω
  have e : (⇑(C.componentCoefficient t ((act t) (n, 1) Y) ω)) =
      fun y => C.componentCoefficient t Y ω (y * n) := by
    funext y
    refine (componentCoefficient_act C t _ _ ω y).trans ?_
    simp only [inv_one, one_mul]
  rwa [e] at h

/-- **The weak part of the constant term of a Levi-radical translate.** For `w` in the Levi
`Z(χ)(F)` and `n` in the radical `U(χ)(F)` of the dynamic parabolic `P(χ)`, the weak part of
the constant term along the powers of `χ(τ)` of `x ↦ E^G_P Y_ω(x w n)` is
`y ↦ δ^{1/2}(w) (E^G_P Y_ω)^w_P(y w)`. -/
theorem weakPart_dynamicConstantTerm_componentCoefficient_mul
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta) (Y : Sections t)
    (ω : GlobalForm.OrbitPoint a ha mu t) (w : rationalPoints G)
    (hw : w ∈ Jacquet.dynamicLeviPoints χ) {n : rationalPoints G}
    (hn : n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints χ)
    (y : Jacquet.dynamicLeviPoints χ) :
    weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ))
        (Jacquet.dynamicConstantTerm χ τ (fun x => C.componentCoefficient t Y ω (x * w * n))) y =
      Jacquet.dynamicHalfModulus χ ⟨w, hw⟩ *
        weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ))
          (Jacquet.dynamicConstantTerm χ τ (C.componentCoefficient t Y ω)) (y * ⟨w, hw⟩) := by
  have h := congrFun (weakPart_dynamicConstantTerm_translate χ τ
    (hasDynamicConstantTerm_componentCoefficient_mul C χ τ hτ t Y ω n) 1 ⟨w, hw⟩) y
  simp only [OneMemClass.coe_one, one_mul] at h
  rw [dynamicConstantTerm_componentCoefficient_mul_radical C χ τ hτ t Y ω hn,
    dynamicHalfModulus_one, one_mul] at h
  exact h

/-- **The weak constant term of a Levi-radical translate.** For `z` in the literal Levi `M'` of
`q` and `n` in the radical `Ū' = U(χ⁻¹)(F)` of the opposite parabolic `P̄' = P(χ⁻¹)`, the weak
constant term along `P̄'` at `m` of `g ↦ E^G_P Y_ω(g z n)` is
`δ_{P̄'}(z)^{1/2} (E^G_P Y_ω)^w_{P̄'}(m z)`. -/
theorem oppositeWeakConstantTerm_mul_levi_radical (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (Y : Sections t) (ω : GlobalForm.OrbitPoint a ha mu t)
    (m z : levi q) {n : rationalPoints G}
    (hn : n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter (C.presentation q).hom)) :
    oppositeWeakConstantTerm (C.presentation q) τ
        (fun g => C.componentCoefficient t Y ω (g * (z : rationalPoints G) * n)) m =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) z.2⟩ *
        oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) (m * z) :=
  weakPart_dynamicConstantTerm_componentCoefficient_mul C _ τ hτ t Y ω _
    (levi_le_oppositeDynamicLevi (C.presentation q) z.2) hn _

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

set_option hygiene false in
local notation "dens" t:max => GlobalForm.componentDensity hG a ha mu C.presentation Q t
set_option hygiene false in
local notation "orbitMeasure" t:max => GlobalSynthesis.componentOrbitMeasure a ha mu hindex t

/-- **The weak integrand in opposite Iwasawa coordinates** (Waldspurger, proof of VI.4.1(ii),
p. 310). If `u` in the radical `U'` of `q` factors as `u = z n k` with `z` in the literal Levi
`M'`, `n` in the radical `Ū' = U(χ⁻¹)(F)` of the opposite parabolic `P̄' = P(χ⁻¹)` and any `k`,
then `e'(u) = δ_{P̄'}(z)^{1/2} ∫_O μ(ω) (E^G_P ((k, 1) v)_ω)^w_{P̄'}(m z) dω`. -/
theorem commonLeviWeakIntegrand_eq_of_mul (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (v : Sections t) (m : levi q) {u : radical q}
    (z : levi q) {n : rationalPoints G}
    (hn : n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter (C.presentation q).hom))
    (k : rationalPoints G) (hu : (z : rationalPoints G) * n * k = u) :
    commonLeviWeakIntegrand C hindex Q τ t q v m u =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) z.2⟩ *
        ∫ ω, (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
            (C.componentCoefficient t ((act t) (k, 1) v) ω) (m * z)
          ∂(orbitMeasure t) := by
  have hfun : ∀ ω, (fun g => C.componentCoefficient t v ω (g * (u : rationalPoints G))) =
      fun g => C.componentCoefficient t ((act t) (k, 1) v) ω
        (g * (z : rationalPoints G) * n) := by
    intro ω
    funext g
    rw [componentCoefficient_act]
    simp only [inv_one, one_mul]
    conv_lhs => rw [← hu]
    simp only [mul_assoc]
  unfold commonLeviWeakIntegrand
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [hfun ω]
  have h := oppositeWeakConstantTerm_mul_levi_radical C τ hτ t q
    ((act t) (k, 1) v : Sections t) ω m z hn
  exact (congrArg (fun x => (dens t) ω * x) h).trans (by ring)

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Convergence of `X^w` from VI.3 (5) and Lemma II.4.3** (Waldspurger, proof of VI.4.1(ii),
p. 310). The rapid decay of the weak-term packet on the common Levi and the integrable majorant
of the opposite Iwasawa weight on the radical imply that the weak integrand `e'` is integrable on
the radical `U'`. -/
theorem commonLeviWeakIntegrabilityStatement_of_inputs
    (hA : CommonLeviWeakPacketDecayStatement C hindex Q hK hPK ρ hi)
    (hB : OppositeIwasawaLeviWeightIntegrabilityStatement hG ν hK ρ hi) :
    CommonLeviWeakIntegrabilityStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hKv hsource hHaar hmem τ hτ t q hq v m
  have hFactor : OppositeIwasawaFactorization (C.presentation q) K :=
    oppositeIwasawaFactorization_of_compactData (C.presentation q) K
      (d (SemistandardSpectralIndex.ofCocharacter hG (-(C.presentation q).cocharacter)))
      (hsource.2.1 _)
  let s : SemistandardLeviCompactTrace q K ν := semistandardLeviCompactTrace hi ν hG hν K hKv q
  obtain ⟨e, he⟩ := hB hν hρ hKv q (C.presentation q) s
  obtain ⟨w, hw, hwb⟩ := he m
  -- the decay constants of the sections
  have hA' := fun Y : Sections t => hA hν hρ hKv hsource hHaar hmem τ hτ t q hq s Y e
  choose c hc using hA'
  -- the translates of `v` by `K` form a finite set
  have hloc : IsLocallyConstant fun k : K => ((act t) ((k : rationalPoints G), 1) v : Sections t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    obtain ⟨H, hH⟩ := componentFirstAction_isSmooth a ha mu d t v
    have hopen : IsOpen {y : K | ((k : rationalPoints G)⁻¹ * (y : rationalPoints G)) ∈ H} :=
      H.isOpen.preimage (continuous_const.mul continuous_subtype_val)
    have hk : k ∈ {y : K | ((k : rationalPoints G)⁻¹ * (y : rationalPoints G)) ∈ H} := by
      show (k : rationalPoints G)⁻¹ * (k : rationalPoints G) ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
    filter_upwards [hopen.mem_nhds hk] with y hy
    have hfix : (act t) ((k : rationalPoints G)⁻¹ * (y : rationalPoints G), 1) v = v :=
      hH ⟨_, hy⟩
    have e1 : ((y : rationalPoints G), (1 : rationalPoints G)) =
        ((k : rationalPoints G), (1 : rationalPoints G)) *
          ((k : rationalPoints G)⁻¹ * (y : rationalPoints G), 1) := by
      ext <;> simp
    rw [e1, map_mul]
    exact congrArg ((act t) ((k : rationalPoints G), 1)) hfix
  have hfin : (Set.range fun k : K =>
      ((act t) ((k : rationalPoints G), 1) v : Sections t)).Finite := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact hloc.range_finite
  obtain ⟨Cst, hCst0, hCst⟩ : ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ k ∈ K, c ((act t) (k, 1) v) ≤ Cst := by
    refine ⟨∑ Y ∈ hfin.toFinset, |c Y|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun k hk => (le_abs_self _).trans ?_⟩
    exact Finset.single_le_sum (f := fun Y => |c Y|) (fun _ _ => abs_nonneg _)
      ((Set.Finite.mem_toFinset hfin).2 ⟨⟨k, hk⟩, rfl⟩)
  -- the weak integrand is invariant under an open subgroup of the radical, hence continuous
  have hcont : Continuous (commonLeviWeakIntegrand C hindex Q τ t q v m) := by
    obtain ⟨H, hH⟩ := componentFirstAction_isSmooth a ha mu d t v
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_)
    have hopen : IsOpen {y : radical q |
        ((u : rationalPoints G)⁻¹ * (y : rationalPoints G)) ∈ H} :=
      H.isOpen.preimage (continuous_const.mul continuous_subtype_val)
    have hu : u ∈ {y : radical q | ((u : rationalPoints G)⁻¹ * (y : rationalPoints G)) ∈ H} := by
      show (u : rationalPoints G)⁻¹ * (u : rationalPoints G) ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
    filter_upwards [hopen.mem_nhds hu] with y hy
    have hfix : (act t) ((u : rationalPoints G)⁻¹ * (y : rationalPoints G), 1) v = v :=
      hH ⟨_, hy⟩
    have hfun : ∀ ω, (fun g => C.componentCoefficient t v ω (g * (y : rationalPoints G))) =
        fun g => C.componentCoefficient t v ω (g * (u : rationalPoints G)) := by
      intro ω
      funext g
      have h2 := componentCoefficient_act C t
        ((u : rationalPoints G)⁻¹ * (y : rationalPoints G), 1) v ω (g * (u : rationalPoints G))
      rw [hfix] at h2
      simp only [inv_one, one_mul] at h2
      rw [h2, mul_assoc, mul_inv_cancel_left]
    unfold commonLeviWeakIntegrand
    simp only [hfun]
  refine (hw.const_mul Cst).mono' hcont.aestronglyMeasurable (Eventually.of_forall ?_)
  intro u
  obtain ⟨z, n, hn, k, hk, hu⟩ :=
    exists_levi_mul_oppositeRadical_mul (C.presentation q) K hFactor (u : rationalPoints G)
  rw [commonLeviWeakIntegrand_eq_of_mul C hindex Q τ hτ t q v m z hn k hu, norm_mul]
  have hXi : 0 ≤ s.model.literalXi s.isCompact s.iwasawa (m * z) :=
    rationalXi_nonneg s.isCompact s.iwasawa _
  have hheight := rationalHeight_nonneg ρ ((m * z : levi q) : rationalPoints G)
  have hpow : 0 ≤ (1 + rationalHeight (F := F) ρ ((m * z : levi q) : rationalPoints G)) ^ (-e) :=
    Real.rpow_nonneg (by linarith) _
  have hbound := hc ((act t) (k, 1) v) (m * z)
  have hwu := hwb u z n k hn hk hu
  calc _ ≤ ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) z.2⟩‖ *
        (c ((act t) (k, 1) v) * s.model.literalXi s.isCompact s.iwasawa (m * z) *
          (1 + rationalHeight (F := F) ρ ((m * z : levi q) : rationalPoints G)) ^ (-e)) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ ≤ ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) z.2⟩‖ *
        (Cst * s.model.literalXi s.isCompact s.iwasawa (m * z) *
          (1 + rationalHeight (F := F) ρ ((m * z : levi q) : rationalPoints G)) ^ (-e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCst k hk) hXi) hpow) (norm_nonneg _)
    _ = Cst * (‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) z.2⟩‖ *
        s.model.literalXi s.isCompact s.iwasawa (m * z) *
          (1 + rationalHeight (F := F) ρ ((m * z : levi q) : rationalPoints G)) ^ (-e)) := by
        ring
    _ ≤ Cst * w u := mul_le_mul_of_nonneg_left hwu hCst0

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
