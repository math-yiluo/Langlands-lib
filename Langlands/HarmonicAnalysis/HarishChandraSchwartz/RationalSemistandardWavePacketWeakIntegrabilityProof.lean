import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetTemperedExponents
import Langlands.Representation.Plancherel.ProductInducedOrbitSecondCompression

/-! # Integrability over the orbit of the weak constant terms of the orbit coefficients

This module proves `OppositeWeakConstantTermIntegrabilityStatement`: for every unit `τ` with
`τⁿ → 0`, every component `t`, every index `q`, every section `Y` and every point `x` of the
literal Levi of `q`, the function `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the orbit.
The weak constant term is continuous in `ω` (`continuous_oppositeWeakConstantTerm`), and the
density is continuous on the compact orbit.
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
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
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
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)
set_option hygiene false in
local notation "χq" => Dynamic.inverseCocharacter (C.presentation q).hom
set_option hygiene false in
local notation "cq" =>
  Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ
set_option hygiene false in
local notation "Dq" =>
  Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
set_option hygiene false in
local notation "bq" => presentationPoint (C.presentation q) τ

set_option maxHeartbeats 4000000 in
/-- **Continuity of the weak constant terms over the orbit** (Waldspurger, Lemma VI.2.1(ii),
for the opposite parabolic `P̄'`). For every unit `τ` with `τⁿ → 0`, every component `t`,
every index `q`, every section `Y` and every point `x` of the literal Levi of `q`, the map
`ω ↦ (E^G_P Y_ω)^w_{P̄'}(x)` is continuous on the orbit. -/
theorem continuous_oppositeWeakConstantTerm (hi : IsMaximalSplitTorus i) (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (Y : Sections t) (x : levi q) :
    Continuous fun ω : GlobalForm.OrbitPoint a ha mu t =>
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x := by
  have := hG.smooth
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (fun g => by
        obtain ⟨p, k, hg⟩ := (d t.1).factorization g
        exact ⟨p, p.property, k, k.property, hg⟩)
  -- The opposite contraction basis of `b = χ(τ)`.
  have hlevi : levi q = Jacquet.dynamicLeviPoints (C.presentation q).hom := by
    change q.levi.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).levi_eq]
  have hrad : radical q =
      BruhatTits.DynamicUnipotentContainment.unipotentPoints (C.presentation q).hom := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).radical_eq]
  have hbasis := Jacquet.hasOppositeIwahoriContractionBasis_cocharPoint
    (C.presentation q).hom τ hτ
  rw [← hlevi, ← hrad] at hbasis
  -- `b` is central in the literal Levi.
  have hz0 : presentationPoint (C.presentation q) τ ∈ Subgroup.center (levi q) := by
    rw [Subgroup.mem_center_iff]
    intro m
    apply Subtype.ext
    have hm : (m : rationalPoints G) ∈ Jacquet.dynamicLeviPoints (C.presentation q).hom := by
      rw [← hlevi]
      exact m.property
    exact (BruhatTits.DynamicUnipotentContainment.commute_cocharPoint
      (C.presentation q).hom hm τ).eq
  let z : Subgroup.center (levi q) := ⟨presentationPoint (C.presentation q) τ, hz0⟩
  -- A level `H ≤ K_t` fixing `(1, x⁻¹) Y` in both factors and contracted by `b`.
  let s : Sections t := (act t) (1, (x : rationalPoints G)⁻¹) Y
  have hsm : IsSmooth (act t) := productInducedSmoothOrbitRepresentation_isSmooth
    (decomposition t.1) (isClosed_radical t.1) (Model t).normCharacters (rep t)
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact (Model t).continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent
  obtain ⟨L, hL⟩ := hsm s
  have hO : IsOpen (({g : rationalPoints G | (g, (1 : rationalPoints G)) ∈ L} ∩
      {g : rationalPoints G | ((1 : rationalPoints G), g) ∈ L}) ∩
        ((d t.1).compact : Set (rationalPoints G))) :=
    ((L.isOpen.preimage (continuous_id.prodMk continuous_const)).inter
      (L.isOpen.preimage (continuous_const.prodMk continuous_id))).inter (d t.1).compact.isOpen
  have h1O : (1 : rationalPoints G) ∈ ({g : rationalPoints G | (g, (1 : rationalPoints G)) ∈ L} ∩
      {g : rationalPoints G | ((1 : rationalPoints G), g) ∈ L}) ∩
        ((d t.1).compact : Set (rationalPoints G)) :=
    Set.mem_inter (Set.mem_inter
      (show ((1 : rationalPoints G), (1 : rationalPoints G)) ∈ L from L.one_mem)
      (show ((1 : rationalPoints G), (1 : rationalPoints G)) ∈ L from L.one_mem))
      (d t.1).compact.one_mem
  obtain ⟨H, hH, hHO, hb, -⟩ := hbasis _ hO h1O
  have hHK : H ≤ (d t.1).compact := fun k hk => (hHO hk).2
  have hs₁ : ∀ k : H, (act t) ((k : rationalPoints G), 1) s = s :=
    fun k => hL ⟨((k : rationalPoints G), 1), (hHO k.property).1.1⟩
  have hs₂ : ∀ k : H, (act t) (1, (k : rationalPoints G)) s = s :=
    fun k => hL ⟨(1, (k : rationalPoints G)), (hHO k.property).1.2⟩
  -- The uniform bound on the central exponents along `radical q`.
  obtain ⟨r₀, hr₀, hbound⟩ := inducedJacquetTemperedExponentBound hG hi t.1 q (C.presentation q)
    (a t.1) (ha t.1) (mu t.1) (rep t) (sq t) τ hτ z rfl
  have hIAc : ∀ A : UnitaryOrbitRepresentative (Model t).normCharacters (rep t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj.contragredient).IsAdmissible := fun A =>
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous _
      ((SmoothRep.isAdmissible_contragredient_iff (compactOpenCofinal_levi (Model t) (d t.1))
        _).mpr A.val.property.2)
  have hθ0 : (0 : ℝ) ≤ max r₀ 0 := le_max_right _ _
  have hθ1 : max r₀ 0 < 1 := max_lt hr₀ one_pos
  -- The point `x` of the literal Levi, in the opposite dynamic Levi.
  let x' : Jacquet.dynamicLeviPoints χq :=
    ⟨(x : rationalPoints G), levi_le_oppositeDynamicLevi (C.presentation q) x.2⟩
  have hP := fun ω : GlobalForm.OrbitPoint a ha mu t =>
    hasDynamicConstantTerm_componentCoefficient C χq τ hτ t Y ω
  have hs : ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (y : rationalPoints G),
      C.componentCoefficient t s ω y = C.componentCoefficient t Y ω ((x : rationalPoints G) * y) :=
    fun ω y => (componentCoefficient_act C t (1, (x : rationalPoints G)⁻¹) Y ω y).trans
      (by simp only [inv_inv, mul_one])
  show Continuous fun ω : GlobalForm.OrbitPoint a ha mu t =>
    weakPart (zpowersHom _ cq) (Jacquet.dynamicConstantTerm χq τ (C.componentCoefficient t Y ω)) x'
  refine continuous_weakPart_of_unitaryOrbitCoefficient
    (decomposition t.1) (isClosed_radical t.1) (isClosed_parabolic t.1) (d t.1).compact
    (d t.1).isCompact (d t.1).factorization (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (Model t) (C.presentation t.1) (d t.1)) (Model t).normCharacters
    (rep t) (Model t).continuous_normCharacters (d t.1).projection_continuous (center t)
    (central t) (mu t.1) (sq t) (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent (Model t).unitaryCoordinates.continuous
    (compactOpenCofinal_levi (Model t) (d t.1)) H hH hHK hb s hs₁ hs₂ hθ0 hθ1
    (Dq x')⁻¹ (Dq cq)⁻¹ (inv_ne_zero (Jacquet.dynamicHalfModulus_ne_zero _ _)) ?_
    (zpowersHom _ cq)
    (fun ω => Jacquet.dynamicConstantTerm χq τ (C.componentCoefficient t Y ω))
    (fun ω => (hP ω).isRightFinite χq τ) x' ?_
  · -- The eigenvalue dichotomy, from the tempered exponent bound.
    intro A ev hev
    by_cases hev0 : ev = 0
    · right
      rw [hev0, mul_zero, norm_zero]
      exact hθ0
    obtain ⟨χ, hχ, hχz⟩ := Jacquet.exists_centralExponent_of_compression_hasEigenvalue
      (radical q) (levi q) (BruhatTits.DynamicUnipotentContainment.unipotentPoints χq)
      (isClosed_radical q) (decomposition q).levi_le_normalizer
      hbasis.hasIwahoriContractionBasis _ (hIAc A) H hH z hb hev0 hev
    have hb2 := hbound A χ (Or.inr hχ)
    have hnorm : ‖(Dq cq)⁻¹ * ev‖ = ‖(χ z : ℂ)‖ := by
      rw [hχz, norm_mul, norm_mul]
      congr 1
      have e1 : ‖(HaarModulus.closedInverseHalfCharacter (radical q) (isClosed_radical q) (levi q)
          (decomposition q).levi_le_normalizer (z : levi q) : ℂ)‖ =
          ((NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
            (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ))⁻¹ := by
        change ‖(Jacquet.inverseHalfCharacter (HaarModulus.closedRestrictCharacter (radical q)
          (isClosed_radical q) (levi q) (decomposition q).levi_le_normalizer)
            (z : levi q) : ℂ)‖ = _
        rw [Jacquet.inverseHalfCharacter_apply, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      rw [e1, norm_inv, oppositeHalfModulus_dynamicCocharPoint, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      rfl
    rw [hnorm]
    rcases hb2.1.lt_or_eq with hlt | heq
    · exact Or.inr ((hb2.2 hlt).trans (le_max_left _ _))
    · exact Or.inl heq
  · -- The constant term along the powers of `χ(τ)⁻¹` from an `ω`-dependent threshold.
    intro ω
    obtain ⟨r₁, hr₁⟩ := (hP ω).isDynamicConstantTerm χq τ x'
    refine ⟨r₁, fun n hn => ?_⟩
    have h1 := hr₁ n hn
    have hj : (zpowersHom _ cq) (Multiplicative.ofAdd (n : ℤ)) = cq ^ n := by
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_natCast]
    have hval : C.componentCoefficient t Y ω
        ((x' * cq ^ n : Jacquet.dynamicLeviPoints χq) : rationalPoints G) =
        C.componentCoefficient t s ω ((((bq : levi q) : rationalPoints G) ^ n)⁻¹) := by
      rw [Subgroup.coe_mul, coe_dynamicCocharPoint_inverse_pow, hs]
    rw [hj, ← h1, hval, Jacquet.dynamicHalfModulus_mul, dynamicHalfModulus_pow, mul_inv, inv_pow,
      mul_assoc]
    rfl

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Integrability of the weak constant terms over the orbit** (Waldspurger, proof of
VI.4.1(ii), pp. 307 and 309). For every unit `τ` with `τⁿ → 0`, every component `t`, every
index `q`, every section `Y` and every point `x` of the literal Levi of `q`, the function
`ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the orbit. The six implication premises
that the statement places before `τ` (`IsGenericCocharacter i ν`, `IsClosedSubgroup ρ`,
`WeakExpansion.IsSpecialVertexCompact ν hi K`, `SourceCompactCompatibility`,
`SourceLeviQuotientHaar` and `ComponentSchwartzMembershipStatement`) are not used. The proof
uses the maximal-split-torus hypothesis `hi` and the convergence `τⁿ → 0`. -/
theorem oppositeWeakConstantTermIntegrability :
    OppositeWeakConstantTermIntegrabilityStatement C hindex Q hK hPK ρ hi := by
  intro _ _ _ _ _ _ τ hτ t q Y x
  let : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    SourcePacket.sourceOrbit_compactSpace (Model t) (a t.1) (ha t.1) (mu t.1) (rep t) (sq t)
  have hd : Continuous (GlobalForm.componentDensity hG a ha mu C.presentation Q t) :=
    SourceForm.continuous_orbitDensity hG (Model t) (C.presentation t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) (Q t)
  have hc := continuous_oppositeWeakConstantTerm C hi τ hτ t q Y x
  exact (BoundedContinuousFunction.mkOfCompact ⟨_, hd.mul hc⟩).integrable _

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
