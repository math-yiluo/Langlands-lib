import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGap
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverage
import Langlands.Representation.Jacquet.ProductCompressionDecay
import Langlands.Representation.Plancherel.ProductInducedOrbitCompressionBound
import Langlands.Representation.Plancherel.DynamicCentralContractionBasis

/-! # Decay of compressed actual semistandard wave packets along a nonconjugate Levi -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

/-- The complex inverse half character has norm the inverse square root of
the restricted Haar modulus. -/
theorem norm_closedInverseHalfCharacter {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [LocallyCompactSpace Γ] [IsTopologicalGroup Γ]
    (U : Subgroup Γ) (hU : IsClosed (U : Set Γ)) (M : Subgroup Γ)
    (hMU : M ≤ Subgroup.normalizer (U : Set Γ)) (m : M) :
    ‖(HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂ)‖ =
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter U hU M hMU m : ℝ≥0) : ℝ))⁻¹ := by
  change ‖(Jacquet.inverseHalfCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m : ℂ)‖ = _
  rw [Jacquet.inverseHalfCharacter_apply, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg _)]

/-- Bounded central exponents of a normalized Jacquet module bound the
compression eigenvalues by the square root of the modulus times the bound. -/
theorem norm_compression_eigenvalue_le_sqrt_mul {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [LocallyCompactSpace Γ] [NonarchimedeanGroup Γ] (N M Nbar : Subgroup Γ)
    (hN : IsClosed (N : Set Γ)) (hMN : M ≤ Subgroup.normalizer N)
    (hbasis : HasIwahoriContractionBasis N M Nbar)
    (A : SmoothRep.{0, u, uV} ℂ Γ) (hA : A.IsAdmissible)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (z : Subgroup.center M)
    (h : IsIwahoriContraction K N M Nbar ((z : M) : Γ))
    (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ χ : Subgroup.center M →* ℂˣ,
      IsCentralExponent
        ((Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A).representation χ →
      ‖(χ z : ℂ)‖ ≤ r) (ev : ℂ)
    (hμ : (compressedAction A.representation A.isSmooth K hK ((z : M) : Γ)).HasEigenvalue ev) :
    ‖ev‖ ≤ (NNReal.sqrt (HaarModulus.closedRestrictCharacter N hN M hMN (z : M) : ℝ≥0) : ℝ) * r := by
  have h1 := norm_normalized_compression_hasEigenvalue_le N M Nbar hN hMN hbasis A hA K hK z h
    r hr hbound hμ
  rw [norm_mul, norm_closedInverseHalfCharacter] at h1
  have hpos : (0 : ℝ) < (NNReal.sqrt (HaarModulus.closedRestrictCharacter N hN M hMN (z : M) :
      ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, NNReal.sqrt_pos]
    exact (HaarModulus.closedRestrictCharacter N hN M hMN (z : M)).ne_zero.bot_lt
  rwa [inv_mul_le_iff₀ hpos] at h1

/-- Elementary scaling step for the normalized packet bound. -/
theorem norm_inv_pow_smul_le {δr : ℝ} (hδ : 0 < δr) (n : ℕ) (P : ℂ) (W B ηU y : ℝ)
    (hp : ‖P‖ ≤ W * (δr ^ n * (B * y * y)) * ηU) :
    ‖((δr ^ n)⁻¹ : ℝ) • P‖ ≤ W * B * ηU * (y * y) := by
  rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hδ.le]
  have hδn : 0 < δr ^ n := pow_pos hδ n
  calc (δr ^ n)⁻¹ * ‖P‖ ≤ (δr ^ n)⁻¹ * (W * (δr ^ n * (B * y * y)) * ηU) :=
        mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hδn.le)
    _ = W * B * ηU * (y * y) := by field_simp

namespace WavePacketPairing

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ p, IsAffine (T p).X.left]
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)

private local instance compressionDecayLeviAffine (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom := (chosenLeviModel p).reductive.isAffineHom

set_option hygiene false in
local notation "rankLevi" p:max =>
  relativeRootRank (semistandardLeviSplitTorus p (chosenLeviModel p).represents)
set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "base" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (base t)
set_option hygiene false in
local notation "coef" t:max => SourcePacket.coefficientMap hG (Model t) (rs t.1) (d t.1)
  (base t) (center t) (central t) (mu t.1) (sq t)

/-- The exponent gap gives a uniform bound `√δ(b) θ`, with `θ < 1`, on the
compression eigenvalues of `b` on both induced factors at every point of the
unitary orbit. -/
theorem exists_compression_eigenvalue_bound
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i))
    (hi : IsMaximalSplitTorus i) (t : Theta) (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q) (hrank : rankLevi q ≤ rankLevi t.1)
    (hnc : ¬ LevisConjugate t.1 q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
    {Ubar : Subgroup (rationalPoints G)}
    (hbasis : HasIwahoriContractionBasis (radical q) (levi q) Ubar)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hb : IsIwahoriContraction H (radical q) (levi q) Ubar ((z : levi q) : rationalPoints G))
    (hIA : ∀ A : UnitaryOrbitRepresentative (Model t).normCharacters (base t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj).IsAdmissible)
    (hIAc : ∀ A : UnitaryOrbitRepresentative (Model t).normCharacters (base t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj.contragredient).IsAdmissible) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ (A : UnitaryOrbitRepresentative (Model t).normCharacters (base t)) (ev : ℂ),
        (compressedAction ((normalizedInductionFunctor (decomposition t.1)
            (isClosed_radical t.1)).obj A.val.obj).representation
          ((normalizedInductionFunctor (decomposition t.1)
            (isClosed_radical t.1)).obj A.val.obj).isSmooth H hH
          ((z : levi q) : rationalPoints G)).HasEigenvalue ev →
        ‖ev‖ ≤ (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
          (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) * θ) ∧
      (∀ (A : UnitaryOrbitRepresentative (Model t).normCharacters (base t)) (ev : ℂ),
        (compressedAction ((normalizedInductionFunctor (decomposition t.1)
            (isClosed_radical t.1)).obj A.val.obj.contragredient).representation
          ((normalizedInductionFunctor (decomposition t.1)
            (isClosed_radical t.1)).obj A.val.obj.contragredient).isSmooth H hH
          ((z : levi q) : rationalPoints G)).HasEigenvalue ev →
        ‖ev‖ ≤ (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
          (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) * θ) := by
  obtain ⟨r, hr1, hrb⟩ := hgap hG hi t.1 q rq hrank hnc (a t.1) (ha t.1) (mu t.1) (base t) (sq t)
    τ hτ z hz
  refine ⟨max r 0, le_max_right _ _, max_lt hr1 one_pos, ?_, ?_⟩
  · intro A ev hev
    exact norm_compression_eigenvalue_le_sqrt_mul (radical q) (levi q) Ubar
      (isClosed_radical q) (decomposition q).levi_le_normalizer hbasis _ (hIA A) H hH z hb _
      (le_max_right _ _) (fun χ hχ => (hrb A χ (Or.inl hχ)).trans (le_max_left _ _)) ev hev
  · intro A ev hev
    exact norm_compression_eigenvalue_le_sqrt_mul (radical q) (levi q) Ubar
      (isClosed_radical q) (decomposition q).levi_le_normalizer hbasis _ (hIAc A) H hH z hb _
      (le_max_right _ _) (fun χ hχ => (hrb A χ (Or.inr hχ)).trans (le_max_left _ _)) ev hev

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- Under the hypotheses of VI.4.1(i), the coefficients of the compressed actual
orbit sections decay like `δ(b)^n` times a uniform geometric factor, at the
central contracting point `b` of the nonconjugate Levi. -/
theorem exists_componentCoefficient_compression_bound
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i))
    (hi : IsMaximalSplitTorus i) (t : Theta) (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q) (hrank : rankLevi q ≤ rankLevi t.1)
    (hnc : ¬ LevisConjugate t.1 q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
    {Ubar : Subgroup (rationalPoints G)}
    (hbasis : HasIwahoriContractionBasis (radical q) (levi q) Ubar)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hHK : H ≤ (d t.1).compact)
    (hb : IsIwahoriContraction H (radical q) (levi q) Ubar ((z : levi q) : rationalPoints G))
    (w : fixedVectors (componentFirstAction a ha mu d t) H.toSubgroup)
    (hw : ∀ k : H, (act t) (1, (k : rationalPoints G)) w.val = w.val) :
    ∃ B : ℝ, ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (n : ℕ),
      ‖(coef t) (((compressedAction (componentFirstAction a ha mu d t)
          (componentFirstAction_isSmooth a ha mu d t) H hH
          ((z : levi q) : rationalPoints G)) ^ n) w).val ω
          (((z : levi q) : rationalPoints G) ^ n)⁻¹‖ ≤
        ((HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q) (levi q)
            (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) ^ n *
          (B * (1 / 2) ^ (n / Q) * (1 / 2) ^ (n / Q)) := by
  have : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (fun g => by
        obtain ⟨p, k, hg⟩ := (d t.1).factorization g
        exact ⟨p, p.property, k, k.property, hg⟩)
  have : CompactSpace (unitaryUnramifiedCharacters (Model t).normCharacters) :=
    (Model t).unitaryCoordinates.symm.toHomeomorph.compactSpace
  have : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    compactSpace_discreteSeriesOrbit (center t) (central t) (mu t.1) (Model t).normCharacters
      (discreteSeriesClass (center t) (central t) (mu t.1) (base t) (sq t))
  have hIA : ∀ A : UnitaryOrbitRepresentative (Model t).normCharacters (base t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj).IsAdmissible := fun A =>
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous A.val.obj A.val.property.2
  have hIAc : ∀ A : UnitaryOrbitRepresentative (Model t).normCharacters (base t),
      ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
        A.val.obj.contragredient).IsAdmissible := fun A =>
    normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous _
      ((SmoothRep.isAdmissible_contragredient_iff (compactOpenCofinal_levi (Model t) (d t.1))
        _).mpr A.val.property.2)
  obtain ⟨θ, hθ0, hθ1, hσ, hτ⟩ := exists_compression_eigenvalue_bound hG a ha mu hgap hi t q rq
    hrank hnc τ hτ z hz hbasis H hH hb hIA hIAc
  have hc₀pos : (0 : ℝ) < (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q)
      (isClosed_radical q) (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, NNReal.sqrt_pos]
    exact (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q) (levi q)
      (decomposition q).levi_le_normalizer (z : levi q)).ne_zero.bot_lt
  have hmain := exists_unitaryOrbitCoefficient_compression_bound
    (decomposition t.1) (isClosed_radical t.1) (isClosed_parabolic t.1) (d t.1).compact
    (d t.1).isCompact (d t.1).factorization (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (Model t) (rs t.1) (d t.1)) (Model t).normCharacters (base t)
    (Model t).continuous_normCharacters (d t.1).projection_continuous (center t) (central t)
    (mu t.1) (sq t) (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent (Model t).unitaryCoordinates.continuous
    (compactOpenCofinal_levi (Model t) (d t.1)) H hH hHK hb hθ0 hθ1 _ hc₀pos hσ hτ
    (componentFirstAction a ha mu d t) rfl (componentFirstAction_isSmooth a ha mu d t) (coef t) rfl
  have hmain2 := hmain w hw
  obtain ⟨B, Q, hQ1, hbound⟩ := hmain2
  refine ⟨B, Q, hQ1, fun ω n => ?_⟩
  have hc2 : (NNReal.sqrt (HaarModulus.closedRestrictCharacter (radical q)
      (isClosed_radical q) (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) ^ (n + n) =
      ((HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q) (levi q)
        (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) ^ n := by
    rw [← two_mul, pow_mul, ← NNReal.coe_pow, NNReal.sq_sqrt]
  exact (hbound ω n).trans_eq (congrArg (· * (B * (1 / 2) ^ (n / Q) * (1 / 2) ^ (n / Q))) hc2)

variable [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (rs t.1) (base t))

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- A uniform bound for the orbit coefficients of a section bounds its actual
packet by the sup of the density times the total orbit mass. -/
theorem norm_componentPacket_le (t : Theta) (v : rationalSemistandardThetaComponentSpace.{u, uV}
      a ha mu d t) (x : rationalPoints G) (Cv Wd : ℝ)
    (hv : ∀ ω : GlobalForm.OrbitPoint a ha mu t, ‖(coef t) v ω x‖ ≤ Cv)
    (hW : ∀ ω : GlobalForm.OrbitPoint a ha mu t,
      ‖GlobalForm.componentDensity hG a ha mu rs Q t ω‖ ≤ Wd) (hW0 : 0 ≤ Wd) :
    ‖packet t v x‖ ≤ Wd * Cv *
      (SourceMeasure.normalizedOrbitMeasure (Model t) (a t.1) (ha t.1) (hindex t.1) (mu t.1)
        (discreteSeriesClass (center t) (central t) (mu t.1) (base t) (sq t))).real Set.univ := by
  change ‖∫ ω, GlobalForm.componentDensity hG a ha mu rs Q t ω * (coef t) v ω x
    ∂(SourceMeasure.normalizedOrbitMeasure (Model t) (a t.1) (ha t.1) (hindex t.1) (mu t.1)
      (discreteSeriesClass (center t) (central t) (mu t.1) (base t) (sq t)))‖ ≤ _
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hW ω) (hv ω) (norm_nonneg _) hW0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- Under the hypotheses of VI.4.1(i), the normalized compressed packets
`δ(b)^{-n} f(C^n w)(b^{-n})` tend to zero. -/
theorem tendsto_componentPacket_compression_zero
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i))
    (hi : IsMaximalSplitTorus i) (t : Theta) (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q) (hrank : rankLevi q ≤ rankLevi t.1)
    (hnc : ¬ LevisConjugate t.1 q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
    {Ubar : Subgroup (rationalPoints G)}
    (hbasis : HasIwahoriContractionBasis (radical q) (levi q) Ubar)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hHK : H ≤ (d t.1).compact)
    (hb : IsIwahoriContraction H (radical q) (levi q) Ubar ((z : levi q) : rationalPoints G))
    (w : fixedVectors (componentFirstAction a ha mu d t) H.toSubgroup)
    (hw : ∀ k : H, (act t) (1, (k : rationalPoints G)) w.val = w.val) :
    Tendsto (fun n : ℕ => ((((HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
        (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ) ^ n)⁻¹ : ℝ) •
      packet t (((compressedAction (componentFirstAction a ha mu d t)
        (componentFirstAction_isSmooth a ha mu d t) H hH
        ((z : levi q) : rationalPoints G)) ^ n) w).val
        (((z : levi q) : rationalPoints G) ^ n)⁻¹) atTop (𝓝 0) := by
  have : CompactSpace (unitaryUnramifiedCharacters (Model t).normCharacters) :=
    (Model t).unitaryCoordinates.symm.toHomeomorph.compactSpace
  have : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    compactSpace_discreteSeriesOrbit (center t) (central t) (mu t.1) (Model t).normCharacters
      (discreteSeriesClass (center t) (central t) (mu t.1) (base t) (sq t))
  obtain ⟨B, Q', hQ1, hbound⟩ := exists_componentCoefficient_compression_bound hG a ha mu d rs
    hgap hi t q rq hrank hnc τ hτ z hz hbasis H hH hHK hb w hw
  obtain ⟨Wd, hWd⟩ : ∃ Wd : ℝ, ∀ ω : GlobalForm.OrbitPoint a ha mu t,
      ‖GlobalForm.componentDensity hG a ha mu rs Q t ω‖ ≤ Wd := by
    have hc : Continuous (fun ω : GlobalForm.OrbitPoint a ha mu t =>
        ‖GlobalForm.componentDensity hG a ha mu rs Q t ω‖) :=
      (SourceForm.continuous_orbitDensity hG (Model t) (rs t.1) (base t) (center t) (central t)
        (mu t.1) (sq t) (Q t)).norm
    obtain ⟨Wd, hW⟩ := (isCompact_range hc).bddAbove
    exact ⟨Wd, fun ω => hW ⟨ω, rfl⟩⟩
  let ηU := (SourceMeasure.normalizedOrbitMeasure (Model t) (a t.1) (ha t.1) (hindex t.1) (mu t.1)
    (discreteSeriesClass (center t) (central t) (mu t.1) (base t) (sq t))).real Set.univ
  let δr : ℝ := ((HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q)
    (levi q) (decomposition q).levi_le_normalizer (z : levi q) : ℝ≥0) : ℝ)
  have hδpos : 0 < δr := NNReal.coe_pos.mpr
    (HaarModulus.closedRestrictCharacter (radical q) (isClosed_radical q) (levi q)
      (decomposition q).levi_le_normalizer (z : levi q)).ne_zero.bot_lt
  refine squeeze_zero_norm (a := fun n : ℕ => max Wd 0 * B * ηU *
    ((1 / 2 : ℝ) ^ (n / Q') * (1 / 2 : ℝ) ^ (n / Q'))) (fun n => ?_) ?_
  · have hp := norm_componentPacket_le hG a ha mu d rs hindex Q t _ _
      (δr ^ n * (B * (1 / 2) ^ (n / Q') * (1 / 2) ^ (n / Q'))) (max Wd 0) (fun ω => hbound ω n)
      (fun ω => (hWd ω).trans (le_max_left _ _)) (le_max_right _ _)
    exact norm_inv_pow_smul_le hδpos n _ _ _ _ _ hp
  · have hdiv : Tendsto (fun n : ℕ => n / Q') atTop atTop :=
      tendsto_atTop_atTop.mpr fun m => ⟨m * Q', fun n hn =>
        (Nat.le_div_iff_mul_le (by omega)).mpr hn⟩
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n / Q')) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv
    simpa using (hpow.mul hpow).const_mul (max Wd 0 * B * ηU)

omit [∀ p, IsAffine (T p).X.left] in
/-- Every semistandard index presented by a cocharacter has a central point of
its literal Levi, the value of the cocharacter at a unit with powers tending to
zero, with an opposite Iwahori contraction basis for the literal radical. -/
theorem exists_central_oppositeIwahoriContractionBasis (q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q) :
    ∃ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) ∧
      ∃ z : Subgroup.center (levi q),
        ((z : levi q) : rationalPoints G) =
          BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ ∧
        HasOppositeIwahoriContractionBasis (radical q) (levi q)
          ((Dynamic.unipotent (Dynamic.inverseCocharacter rq.hom)).carrier (Over.mk (𝟙 _)))
          ((z : levi q) : rationalPoints G) := by
  have := hG.smooth
  have := hG.isSeparated
  obtain ⟨τ, hτ⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  obtain ⟨hmem, hbasis⟩ := dynamic_oppositeIwahoriContractionBasis_cocharPoint rq.hom τ hτ
  have hlevi : levi q = (Dynamic.centralizer rq.hom).carrier (Over.mk (𝟙 _)) := by
    change q.levi.carrier (Over.mk (𝟙 _)) = _
    rw [← rq.levi_eq]
  have hrad : radical q = (Dynamic.unipotent rq.hom).carrier (Over.mk (𝟙 _)) := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← rq.radical_eq]
  have hmemq : BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ ∈ levi q := by
    rw [hlevi]
    exact hmem
  let z0 : levi q := ⟨_, hmemq⟩
  have hz0 : z0 ∈ Subgroup.center (levi q) := by
    rw [Subgroup.mem_center_iff]
    intro m
    apply Subtype.ext
    have hm : (m : rationalPoints G) ∈ (Dynamic.centralizer rq.hom).carrier (Over.mk (𝟙 _)) := by
      rw [← hlevi]
      exact m.property
    exact (BruhatTits.DynamicUnipotentContainment.commute_cocharPoint rq.hom hm τ).eq
  refine ⟨τ, hτ, ⟨z0, hz0⟩, rfl, ?_⟩
  change HasOppositeIwahoriContractionBasis (radical q) (levi q)
    ((Dynamic.unipotent (Dynamic.inverseCocharacter rq.hom)).carrier (Over.mk (𝟙 _)))
    (BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom τ)
  rw [hlevi, hrad]
  exact hbasis

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- Given the normalized radical truncation limit of VI.4.1(1)–(2) and the
exponent gap, the normalized induced constant term of an actual packet along a
nonconjugate Levi of at most the source rank vanishes at `(1, m)`. -/
theorem constantTermInd_one_eq_zero_of_radicalLimit
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i))
    (hi : IsMaximalSplitTorus i) (t : Theta)
    (hlim : RadicalTruncationLimitStatement hG a ha mu d rs hindex Q t)
    (q : SemistandardSpectralIndex i) (rq : CocharacterPresentation hG q)
    (hrank : rankLevi q ≤ rankLevi t.1) (hnc : ¬ LevisConjugate t.1 q)
    (muU : Measure (radical q)) [muU.IsHaarMeasure] [muU.Regular]
    (v : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d t) (m : levi q)
    (hint : Integrable (fun u : radical q =>
      packet t v ((m : rationalPoints G) * (u : rationalPoints G))) muU) :
    constantTermInd muU (semistandardUnipotentModulus q) (packet t v) 1 m = 0 := by
  obtain ⟨τ, hτ, z, hz, hbasisO⟩ := exists_central_oppositeIwahoriContractionBasis hG q rq
  have : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have hsm : IsSmooth (act t) :=
    productInducedSmoothOrbitRepresentation_isSmooth
      (decomposition t.1) (isClosed_radical t.1) (Model t).normCharacters (base t)
      (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact
      (Model t).continuous_normCharacters (d t.1).projection_continuous (d t.1).factorization
      (Model t).unitaryCoordinates.toMulEquiv (Model t).unitaryCoordinates_hasLaurent
  obtain ⟨L, hL⟩ := hsm ((act t) (1, (m : rationalPoints G)⁻¹) v)
  let O : Set (rationalPoints G) :=
    ({g | ((g, 1) : rationalPoints G × rationalPoints G) ∈ L} ∩
      {g | ((1, g) : rationalPoints G × rationalPoints G) ∈ L}) ∩ ((d t.1).compact : Set _)
  have hO : IsOpen O :=
    ((L.isOpen.preimage (continuous_id.prodMk continuous_const)).inter
      (L.isOpen.preimage (continuous_const.prodMk continuous_id))).inter (d t.1).compact.isOpen
  have h1 : (1 : rationalPoints G) ∈ O := ⟨⟨L.one_mem, L.one_mem⟩, (d t.1).compact.one_mem⟩
  obtain ⟨K, hK, hKO, hb, -⟩ := hbasisO O hO h1
  have hfix1 : (act t) (1, (m : rationalPoints G)⁻¹) v ∈
      fixedVectors (componentFirstAction a ha mu d t) K.toSubgroup :=
    fun k => hL ⟨((k : rationalPoints G), 1), (hKO k.property).1.1⟩
  have hfix2 : ∀ k : K, (act t) (1, (k : rationalPoints G))
      ((act t) (1, (m : rationalPoints G)⁻¹) v) = (act t) (1, (m : rationalPoints G)⁻¹) v :=
    fun k => hL ⟨(1, (k : rationalPoints G)), (hKO k.property).1.2⟩
  have hKK : K ≤ (d t.1).compact := fun k hk => (hKO hk).2
  have hT := tendsto_componentPacket_compression_zero hG a ha mu d rs hindex Q hgap hi t q rq
    hrank hnc τ hτ z hz hbasisO.hasIwahoriContractionBasis K hK hKK hb
    ⟨(act t) (1, (m : rationalPoints G)⁻¹) v, hfix1⟩ hfix2
  have hL9 := hlim q K hK (z : levi q) _ hb muU v m hfix1 hint
  refine tendsto_nhds_unique hL9 ?_
  have h3 := (hT.const_mul ((muU.real {u : radical q | (u : rationalPoints G) ∈ K} : ℂ))).const_mul
    (((NNReal.sqrt (semistandardUnipotentModulus q m) : ℝ)) : ℂ)
  rw [mul_zero, mul_zero] at h3
  refine h3.congr (fun n => ?_)
  exact congrArg ((((NNReal.sqrt (semistandardUnipotentModulus q m) : ℝ)) : ℂ) * ·)
    (mul_smul_comm _ _ _)

end WavePacketPairing

end Langlands.HarishChandraSchwartz.RationalSemistandard
