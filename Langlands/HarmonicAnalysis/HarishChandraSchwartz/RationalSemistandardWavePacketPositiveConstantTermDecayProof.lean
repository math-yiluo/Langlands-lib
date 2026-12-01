import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketCompressionDecay
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetTemperedExponents
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartRecurrence
import Langlands.Representation.Plancherel.ProductInducedOrbitPositivePartBound

/-! # Decay of the positive constant term of the compressed sections

Proof of `OppositePositiveConstantTermDecayStatement` (Waldspurger's bound (4) in the proof of
Proposition VI.4.1, p. 308). Let `a = χ(τ)` be the contracting point of the literal Levi `M'`
and `c₀ = δ_{U'}(a)^{1/2}`. The central exponents of the normalized Jacquet modules along `U'`
of the representations induced from the unitary orbit and from their contragredients satisfy
`|χ(a)| ≤ 1`, and `|χ(a)| ≤ r₀ < 1` when `|χ(a)| < 1`, uniformly on the orbit
(`inducedJacquetTemperedExponentBound`). Hence the compression eigenvalues of `a` on both induced
factors have modulus at most `c₀`, and at most `c₀ r₀` when they have modulus `< c₀`. The
constant term along `P̄'` of a compressed orbit coefficient, read along the powers of `a⁻¹`, is a
right-finite function on `ℤ` that equals `k ↦ c₀⁻ᵏ E(Cⁿ w)_ω(a⁻ᵏ)` for large `k`, so the
positive part is bounded by `exists_unitaryOrbitCoefficient_positivePart_bound`.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
  Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

/-- If `‖w‖ = s⁻¹` with `s > 0`, and `w x` satisfies `‖w x‖ ≤ 1` and `‖w x‖ ≤ θ` whenever
`‖w x‖ < 1`, then `‖x‖ ≤ s`, and `‖x‖ ≤ s θ` whenever `‖x‖ < s`. -/
theorem norm_le_of_norm_inv_mul_le {s θ : ℝ} (hs : 0 < s) {w x : ℂ} (hw : ‖w‖ = s⁻¹)
    (h : ‖w * x‖ ≤ 1 ∧ (‖w * x‖ < 1 → ‖w * x‖ ≤ θ)) :
    ‖x‖ ≤ s ∧ (‖x‖ < s → ‖x‖ ≤ s * θ) := by
  rw [norm_mul, hw] at h
  refine ⟨?_, fun hlt => ?_⟩
  · have h1 := h.1
    rw [inv_mul_le_iff₀ hs, mul_one] at h1
    exact h1
  · have hlt' : s⁻¹ * ‖x‖ < 1 := by
      rw [inv_mul_lt_iff₀ hs, mul_one]
      exact hlt
    have h2 := h.2 hlt'
    rwa [inv_mul_le_iff₀ hs] at h2

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

/-- The modulus `δ_{U'}` of the radical of `q` is the modulus character of the conjugation
action of the literal Levi `M'` on the literal radical `U'`. -/
theorem semistandardUnipotentModulus_apply (q : SemistandardSpectralIndex i) (m : levi q) :
    semistandardUnipotentModulus q m = HaarModulus.closedRestrictCharacter (radical q)
      (isClosed_radical q) (levi q) (decomposition q).levi_le_normalizer m :=
  rfl

/-- The positive part along `j` of the zero function is zero. -/
theorem positivePart_zero_fun {M : Type*} [Group M] {A : Type*} [CommGroup A] (j : A →* M) :
    positivePart j (0 : M → ℂ) = 0 := by
  have h0 : weakPart j (0 : M → ℂ) = 0 :=
    weakPart_eq_of_mem j (Submodule.zero_mem _) (by rw [sub_zero]; exact Submodule.zero_mem _)
  rw [positivePart, h0, sub_zero]

/-- **Positive part of a constant term, read along the powers of `χ(τ)`.** Let `c = χ(τ)`.
Suppose that every right-finite function `s` on `ℤ` which, for all large `k`, equals
`k ↦ δ^{1/2}(c)⁻ᵏ f(cᵏ)` has positive part at most `P ≥ 0` at `n`. Then the positive part along
the powers of `c` of the constant term of `f` has modulus at most `P` at `cⁿ`. If `f` has a
right-finite constant term `f_P`, then `s(k) = f_P(cᵏ)` is such a function and its positive part
at `n` is the positive part of `f_P` at `cⁿ`; otherwise the constant term is `0`. -/
theorem norm_positivePart_dynamicConstantTerm_le
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ) (f : rationalPoints G → ℂ) (n : ℕ)
    {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ s : Multiplicative ℤ → ℂ, IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s →
      ∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) =
        (Jacquet.dynamicHalfModulus χ (Jacquet.dynamicCocharPoint χ τ) ^ k)⁻¹ *
          f ((Jacquet.dynamicCocharPoint χ τ ^ k : Jacquet.dynamicLeviPoints χ) :
            rationalPoints G)) →
      ‖positivePart (MonoidHom.id (Multiplicative ℤ)) s (Multiplicative.ofAdd (n : ℤ))‖ ≤ P) :
    ‖positivePart (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ))
        (Jacquet.dynamicConstantTerm χ τ f) (Jacquet.dynamicCocharPoint χ τ ^ n)‖ ≤ P := by
  classical
  by_cases hD : Jacquet.HasDynamicConstantTerm χ τ f
  · have hRF : IsRightFinite (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ)).range
        (Jacquet.dynamicConstantTerm χ τ f) := by
      rw [Subgroup.range_zpowersHom]
      exact Jacquet.HasDynamicConstantTerm.isRightFinite χ τ hD
    have hpt : (1 : Jacquet.dynamicLeviPoints χ) *
        zpowersHom _ (Jacquet.dynamicCocharPoint χ τ) (Multiplicative.ofAdd (n : ℤ)) =
        Jacquet.dynamicCocharPoint χ τ ^ n := by
      rw [one_mul, zpowersHom_apply, toAdd_ofAdd, zpow_natCast]
    rw [← hpt, positivePart_mul_apply_of_isRightFinite _ 1 hRF]
    obtain ⟨k₀, hk₀⟩ := Jacquet.HasDynamicConstantTerm.isDynamicConstantTerm χ τ hD 1
    refine h _ (isRightFinite_restrictAlong _ 1 hRF) k₀ fun k hk => ?_
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_natCast, ← hk₀ k hk, one_mul, dynamicHalfModulus_pow]
  · rw [Jacquet.dynamicConstantTerm, dite_eq_right_of_eq_false (eq_false hD), positivePart_zero_fun,
      Pi.zero_apply, norm_zero]
    exact hP

section Bound

variable (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)

set_option hygiene false in
local notation "ThetaB" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "ModelB" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "repB" t:max => orbitRepresentative (ModelB t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sqB" t:max => orbitRepresentative_isSquareIntegrable
  (ModelB t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "centerB" t:max => (ModelB t).splitCenter (a t.1)
set_option hygiene false in
local notation "centralB" t:max => (ModelB t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "actB" t:max => SourceForm.smoothAction (ModelB t) (d t.1) (repB t)
set_option hygiene false in
local notation "coefB" t:max => SourcePacket.coefficientMap hG (ModelB t) (rs t.1) (d t.1)
  (repB t) (centerB t) (centralB t) (mu t.1) (sqB t)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- **Uniform decay of the positive part of compressed component coefficients.** Let
`z = χ(τ)` be a central point of the literal Levi `M'` of `q`, with `τⁿ → 0`, contracting a
compact open subgroup `H` with Iwahori factorization, and let `c₀ = δ_{U'}(z)^{1/2}`. For a
section `w` fixed by `H` in both factors there are `N₀`, `B ≥ 0` and `0 ≤ r < 1` such that, for
every orbit point `ω` and every `n ≥ N₀`, every right-finite function `s` on `ℤ` that equals
`k ↦ c₀⁻ᵏ E(Cⁿ w)_ω(z⁻ᵏ)` for all large `k` has positive part at most `B c₀ⁿ rⁿ` at `n`. -/
theorem exists_componentCoefficient_positivePart_bound
    (hi : IsMaximalSplitTorus i) (t : ThetaB) (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
    {Ubar : Subgroup (rationalPoints G)}
    (hbasis : HasIwahoriContractionBasis (radical q) (levi q) Ubar)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hb : IsIwahoriContraction H (radical q) (levi q) Ubar ((z : levi q) : rationalPoints G))
    (w : fixedVectors (componentFirstAction a ha mu d t) H.toSubgroup)
    (hw : ∀ k : H, (actB t) (1, (k : rationalPoints G)) w.val = w.val) :
    ∃ (N₀ : ℕ) (B r : ℝ), 0 ≤ B ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (n : ℕ), N₀ ≤ n →
        ∀ s : Multiplicative ℤ → ℂ, IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s →
        ∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) =
          ((((NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
            (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) : ℂ)) ^ k)⁻¹ *
          (coefB t) (((compressedAction (componentFirstAction a ha mu d t)
            (componentFirstAction_isSmooth a ha mu d t) H hH
            ((z : levi q) : rationalPoints G)) ^ n) w).val ω
            (((z : levi q) : rationalPoints G) ^ k)⁻¹) →
        ‖positivePart (MonoidHom.id (Multiplicative ℤ)) s (Multiplicative.ofAdd (n : ℤ))‖ ≤
          B * (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
            (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) ^ n *
            r ^ n := by
  have : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (fun g => by
        obtain ⟨p, k, hg⟩ := (d t.1).factorization g
        exact ⟨p, p.property, k, k.property, hg⟩)
  have : CompactSpace (unitaryUnramifiedCharacters (ModelB t).normCharacters) :=
    (ModelB t).unitaryCoordinates.symm.toHomeomorph.compactSpace
  have : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    compactSpace_discreteSeriesOrbit (centerB t) (centralB t) (mu t.1) (ModelB t).normCharacters
      (discreteSeriesClass (centerB t) (centralB t) (mu t.1) (repB t) (sqB t))
  have hIA : ∀ A : UnitaryOrbitRepresentative (ModelB t).normCharacters (repB t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj).IsAdmissible := fun A =>
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous A.val.obj A.val.property.2
  have hIAc : ∀ A : UnitaryOrbitRepresentative (ModelB t).normCharacters (repB t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj.contragredient).IsAdmissible := fun A =>
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous _
      ((SmoothRep.isAdmissible_contragredient_iff (compactOpenCofinal_levi (ModelB t) (d t.1))
        _).mpr A.val.property.2)
  obtain ⟨r₀, hr₀1, hr₀⟩ := inducedJacquetTemperedExponentBound hG hi t.1 q rq (a t.1) (ha t.1)
    (mu t.1) (repB t) (sqB t) τ hτ z hz
  set c₀ : ℝ := (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
    (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) with hc₀def
  have hc₀ : 0 < c₀ := by
    rw [hc₀def, NNReal.coe_pos, NNReal.sqrt_pos]
    exact (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q) (levi q)
      (decomposition q).levi_le_normalizer (z : levi q)).ne_zero.bot_lt
  have hw0 : ‖(HaarModulus.closedInverseHalfCharacter (radical q) (isClosed_radical q) (levi q)
      (decomposition q).levi_le_normalizer (z : levi q) : ℂ)‖ = c₀⁻¹ :=
    norm_closedInverseHalfCharacter _ _ _ _ _
  have key : ∀ X : SmoothRep.{0, u, max u uV} ℂ (rationalPoints G), X.IsAdmissible →
      (∀ χ : Subgroup.center (levi q) →* ℂˣ,
        IsCentralExponent ((normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
          (decomposition q).levi_le_normalizer).obj X).representation χ →
        ‖(χ z : ℂ)‖ ≤ 1 ∧ (‖(χ z : ℂ)‖ < 1 → ‖(χ z : ℂ)‖ ≤ r₀)) →
      ∀ ev : ℂ, (compressedAction X.representation X.isSmooth H hH
        ((z : levi q) : rationalPoints G)).HasEigenvalue ev →
      ‖ev‖ ≤ c₀ ∧ (‖ev‖ < c₀ → ‖ev‖ ≤ c₀ * max r₀ 0) := by
    intro X hX hXb ev hev
    have hP := normalized_compression_eigenvalue_pred (radical q) (levi q) Ubar
      (isClosed_radical q) (decomposition q).levi_le_normalizer hbasis X hX H hH z hb
      (fun v : ℂ => ‖v‖ ≤ 1 ∧ (‖v‖ < 1 → ‖v‖ ≤ max r₀ 0))
      ⟨by rw [norm_zero]; exact zero_le_one,
        fun _ => by rw [norm_zero]; exact le_max_right _ _⟩
      (fun χ hχ => ⟨(hXb χ hχ).1, fun hlt => ((hXb χ hχ).2 hlt).trans (le_max_left _ _)⟩) hev
    exact norm_le_of_norm_inv_mul_le hc₀ hw0 hP
  have hσ : ∀ (A : UnitaryOrbitRepresentative (ModelB t).normCharacters (repB t)) (ev : ℂ),
      (compressedAction ((normalizedInductionFunctor (decomposition t.1)
          (isClosed_radical t.1)).obj A.val.obj).representation
        ((normalizedInductionFunctor (decomposition t.1)
          (isClosed_radical t.1)).obj A.val.obj).isSmooth H hH
        ((z : levi q) : rationalPoints G)).HasEigenvalue ev → ‖ev‖ ≤ c₀ :=
    fun A ev hev => (key _ (hIA A) (fun χ hχ => hr₀ A χ (Or.inl hχ)) ev hev).1
  have hτ' : ∀ (A : UnitaryOrbitRepresentative (ModelB t).normCharacters (repB t)) (ev : ℂ),
      (compressedAction ((normalizedInductionFunctor (decomposition t.1)
          (isClosed_radical t.1)).obj A.val.obj.contragredient).representation
        ((normalizedInductionFunctor (decomposition t.1)
          (isClosed_radical t.1)).obj A.val.obj.contragredient).isSmooth H hH
        ((z : levi q) : rationalPoints G)).HasEigenvalue ev →
      ‖ev‖ ≤ c₀ ∧ (‖ev‖ < c₀ → ‖ev‖ ≤ c₀ * max r₀ 0) :=
    fun A ev hev => key _ (hIAc A) (fun χ hχ => hr₀ A χ (Or.inr hχ)) ev hev
  obtain ⟨N₀, B, r, hr0, hr1, hmain⟩ := exists_unitaryOrbitCoefficient_positivePart_bound
    (decomposition t.1) (isClosed_radical t.1) (isClosed_parabolic t.1) (d t.1).compact
    (d t.1).isCompact (d t.1).factorization (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (ModelB t) (rs t.1) (d t.1)) (ModelB t).normCharacters
    (repB t) (ModelB t).continuous_normCharacters (d t.1).projection_continuous (centerB t)
    (centralB t) (mu t.1) (sqB t) (ModelB t).unitaryCoordinates.toMulEquiv
    (ModelB t).unitaryCoordinates_hasLaurent (ModelB t).unitaryCoordinates.continuous
    (compactOpenCofinal_levi (ModelB t) (d t.1)) H hH hb (le_max_right r₀ 0)
    (max_lt hr₀1 one_pos) c₀ hc₀ hσ hτ' (componentFirstAction a ha mu d t) rfl
    (componentFirstAction_isSmooth a ha mu d t) (coefB t) rfl w hw
  refine ⟨N₀, max B 0, r, le_max_right _ _, hr0, hr1, fun ω n hn s hs k₀ htail => ?_⟩
  exact (hmain ω n hn s hs k₀ htail).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hc₀.le _)) (pow_nonneg hr0 _))

/-- `exists_componentCoefficient_positivePart_bound` with the modulus written as
`semistandardUnipotentModulus q`. -/
theorem exists_componentCoefficient_positivePart_bound'
    (hi : IsMaximalSplitTorus i) (t : ThetaB) (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
    {Ubar : Subgroup (rationalPoints G)}
    (hbasis : HasIwahoriContractionBasis (radical q) (levi q) Ubar)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hb : IsIwahoriContraction H (radical q) (levi q) Ubar ((z : levi q) : rationalPoints G))
    (w : fixedVectors (componentFirstAction a ha mu d t) H.toSubgroup)
    (hw : ∀ k : H, (actB t) (1, (k : rationalPoints G)) w.val = w.val) :
    ∃ (N₀ : ℕ) (B r : ℝ), 0 ≤ B ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (n : ℕ), N₀ ≤ n →
        ∀ s : Multiplicative ℤ → ℂ, IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s →
        ∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) =
          ((((NNReal.sqrt (semistandardUnipotentModulus q (z : levi q) : ℝ≥0) : ℝ) : ℂ)) ^ k)⁻¹ *
          (coefB t) (((compressedAction (componentFirstAction a ha mu d t)
            (componentFirstAction_isSmooth a ha mu d t) H hH
            ((z : levi q) : rationalPoints G)) ^ n) w).val ω
            (((z : levi q) : rationalPoints G) ^ k)⁻¹) →
        ‖positivePart (MonoidHom.id (Multiplicative ℤ)) s (Multiplicative.ofAdd (n : ℤ))‖ ≤
          B * (NNReal.sqrt (semistandardUnipotentModulus q (z : levi q) : ℝ≥0) : ℝ) ^ n * r ^ n := by
  rw [semistandardUnipotentModulus_apply]
  exact exists_componentCoefficient_positivePart_bound hG a ha mu d rs hi t q rq τ hτ z hz hbasis
    H hH hb w hw

end Bound

section Target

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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **Decay of the positive constant term of the compressed sections** (Waldspurger's bound
(4) in the proof of Proposition VI.4.1, p. 308): `OppositePositiveConstantTermDecayStatement`
holds for all its data. -/
theorem oppositePositiveConstantTermDecay :
    OppositePositiveConstantTermDecayStatement C hindex Q hK hPK ρ hi := by
  classical
  intro _ _ _ _ _ _ τ hτ t q H hH hb w hw
  have := hG.smooth
  have := hG.isSeparated
  obtain ⟨hmem, hbasisO⟩ :=
    dynamic_oppositeIwahoriContractionBasis_cocharPoint (C.presentation q).hom τ hτ
  have hlevi : levi q = (Dynamic.centralizer (C.presentation q).hom).carrier (Over.mk (𝟙 _)) := by
    change q.levi.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).levi_eq]
  have hrad : radical q = (Dynamic.unipotent (C.presentation q).hom).carrier (Over.mk (𝟙 _)) := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).radical_eq]
  have hbasis : HasIwahoriContractionBasis (radical q) (levi q)
      (BruhatTits.DynamicUnipotentContainment.unipotentPoints
        (Dynamic.inverseCocharacter (C.presentation q).hom)) := by
    rw [hlevi, hrad]
    exact hbasisO.hasIwahoriContractionBasis
  have hz0 : presentationPoint (C.presentation q) τ ∈ Subgroup.center (levi q) := by
    rw [Subgroup.mem_center_iff]
    intro m
    apply Subtype.ext
    have hm : (m : rationalPoints G) ∈
        (Dynamic.centralizer (C.presentation q).hom).carrier (Over.mk (𝟙 _)) := by
      rw [← hlevi]
      exact m.property
    exact (BruhatTits.DynamicUnipotentContainment.commute_cocharPoint
      (C.presentation q).hom hm τ).eq
  let z : Subgroup.center (levi q) := ⟨presentationPoint (C.presentation q) τ, hz0⟩
  obtain ⟨N₀, B, r, hB, hr0, hr1, hmain⟩ := exists_componentCoefficient_positivePart_bound' hG a
    ha mu d C.presentation hi t q (C.presentation q) τ hτ z rfl hbasis H hH hb w
    (fun k => hw k k.property)
  refine ⟨N₀, B, r, hr0, hr1, fun n hn ω => ?_⟩
  unfold oppositePositiveConstantTerm
  refine norm_positivePart_dynamicConstantTerm_le _ τ _ n
    (mul_nonneg (mul_nonneg hB (pow_nonneg (NNReal.coe_nonneg _) _)) (pow_nonneg hr0 _))
    fun s hs k₀ htail => hmain ω n hn s hs k₀ fun k hk => ?_
  have h1 := htail k hk
  rw [oppositeHalfModulus_dynamicCocharPoint, coe_dynamicCocharPoint_inverse_pow] at h1
  exact h1

end Target

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
