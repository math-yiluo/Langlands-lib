import Langlands.Representation.Unitary.CountableDualAdmissible
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitFourierInversion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ProductInducedOrbitLeviPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardNestedFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.Representation.Plancherel.FormalDegreeComparisons

/-! # The Fourier transform of a finite sum of orbit wave packets on a literal Levi -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal ENNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

local instance leviFourierModelAffineHom : IsAffineHom m.scheme.X.hom :=
  m.reductive.isAffineHom
local instance leviFourierModelAffine : IsAffine m.scheme.X.left :=
  isAffine_of_isAffineHom m.scheme.X.hom
local instance leviFourierModelSmooth : Smooth m.scheme.X.hom := m.reductive.smooth
local instance leviFourierModelFiniteType : LocallyOfFiniteType m.scheme.X.hom :=
  inferInstance
local instance leviFourierModelTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X
local instance leviFourierModelNonarchimedean :
    NonarchimedeanGroup (rationalPoints m.scheme) :=
  rationalPoints_nonarchimedeanGroup m.scheme

set_option hygiene false in
local notation "𝐌" => levi p
set_option hygiene false in
local notation "𝐋" => m.scheme
set_option hygiene false in
local notation "νM" => m.normCharacters
set_option hygiene false in
local notation "eM" => m.pointHomeomorph

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  (s : T.toGrp ⟶ 𝐋)

set_option hygiene false in
local notation "CM" => m.splitCenter s

variable (hs : IsSplitComponent s) (hindex : (RenardCartan.splitValuationImage s).FiniteIndex)
  [(m.splitCenter s).Normal] [(rationalPoints.map s).range.Normal]
  [MeasurableSpace (𝐌 ⧸ m.splitCenter s)] [BorelSpace (𝐌 ⧸ m.splitCenter s)]
  (mu : Measure (𝐌 ⧸ m.splitCenter s)) [mu.IsHaarMeasure]

set_option hygiene false in
local notation "hCM" => m.splitCenter_le_center s hs

include hs in
omit [LocallyOfFiniteType G.X.hom] [IsAffine T.X.left] [(m.splitCenter s).Normal]
  [(rationalPoints.map s).range.Normal] [MeasurableSpace (𝐌 ⧸ m.splitCenter s)]
  [BorelSpace (𝐌 ⧸ m.splitCenter s)] in
/-- The split centre `A_M` is closed in the literal Levi: it is the image under the point
homeomorphism `eM` of the closed image of the split component. -/
theorem isClosed_splitCenter : IsClosed (CM : Set 𝐌) := by
  have h := isClosed_range_splitComponent 𝐋 s hs
  have himage : (CM : Set 𝐌) = eM '' ((rationalPoints.map s).range : Set (rationalPoints 𝐋)) :=
    rfl
  rw [himage]
  exact (eM).toHomeomorph.isClosedMap _ h

/-- The discrete-series class of the chosen representative of an orbit class. -/
abbrev orbitClassBase (O : OrbitClass m s hs mu) : DiscreteSeriesClass.{u, uV} CM hCM mu :=
  discreteSeriesClass CM hCM mu (orbitRepresentative m s hs mu O)
    (orbitRepresentative_isSquareIntegrable m s hs mu O)

omit [IsAffine T.X.left] [(rationalPoints.map s).range.Normal]
  [BorelSpace (𝐌 ⧸ m.splitCenter s)] in
/-- Every point of the orbit of the base class of `O` lies in the orbit class `O`. -/
theorem mk_orbitClassBase_orbit (O : OrbitClass m s hs mu)
    (x : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu O)) :
    (Quotient.mk _ x.val : OrbitClass m s hs mu) = O := by
  exact (Quotient.sound (MulAction.orbitRel_apply.mpr x.property)).trans
    (mk_discreteSeriesClass_orbitRepresentative m s hs mu O)

omit [IsAffine T.X.left] [(rationalPoints.map s).range.Normal]
  [BorelSpace (𝐌 ⧸ m.splitCenter s)] in
/-- The twist law of the restrictions to `A_M` of the central characters on an orbit. -/
theorem splitCentralCharacter_orbitMap (omega : DiscreteSeriesClass.{u, uV} CM hCM mu)
    (χ : unitaryUnramifiedCharacters νM) (a : CM) :
    ((discreteSeriesCentralRestriction CM hCM mu CM hCM
        (discreteSeriesOrbitMap CM hCM mu νM omega χ).val a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) *
        (discreteSeriesCentralRestriction CM hCM mu CM hCM omega a : ℂ) := by
  rw [discreteSeriesCentralRestriction_orbitMap, Circle.coe_mul,
    unitaryUnramifiedCircleCharacter_coe]

open Classical in
omit [IsAffine T.X.left] [(rationalPoints.map s).range.Normal]
  [BorelSpace (𝐌 ⧸ m.splitCenter s)] in
/-- **The pairing tensors of an orbit section over one central fibre.** Let `A` be a member of
the orbit `O'` and `η` the restriction to `A_M` of its central character. On the orbit of `O₀`,
the sum of the pairing tensors into `A` of a coherent section over the points with central
restriction `η` is the value at `A` of the section if `O₀ = O'`, and `0` otherwise. -/
theorem finsum_unitaryOrbitPairingTensor
    (Ψ : ∀ O : OrbitClass m s hs mu, OrbitSections m (orbitRepresentative m s hs mu O))
    (hΨ : ∀ O, Ψ O ∈ coherentProductInducedOrbitSections νM (orbitRepresentative m s hs mu O)
      (decomposition p) (isClosed_radical p))
    (O₀ O' : OrbitClass m s hs mu)
    (A : UnitaryOrbitRepresentative νM (orbitRepresentative m s hs mu O'))
    (x : rationalPoints G × rationalPoints G) :
    ∑ᶠ y ∈ {y : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu O₀) |
        discreteSeriesCentralRestriction CM hCM mu CM hCM y.val =
          discreteSeriesCentralRestriction CM hCM mu CM hCM
            (unitaryOrbitRepresentativeDiscreteSeriesOrbit νM (orbitRepresentative m s hs mu O')
              CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A).val},
      unitaryOrbitPairingTensor (decomposition p) (isClosed_radical p) νM
        (orbitRepresentative m s hs mu O₀) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu O₀) A.val (Ψ O₀) y x =
    if O₀ = O' then
      semistandardCoefficientEval (Ψ O' A) x
    else 0 := by
  have hA := unitaryOrbitRepresentative_isDiscreteSeries νM (orbitRepresentative m s hs mu O')
    CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A
  split_ifs with hO
  · subst hO
    rw [finsum_eq_single _ (unitaryOrbitRepresentativeDiscreteSeriesOrbit νM
      (orbitRepresentative m s hs mu O₀) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu O₀) A) fun y hy => ?_]
    · rw [finsum_eq_if, ite_eq_left]
      · exact unitaryOrbitPairingTensor_representative (decomposition p) (isClosed_radical p) νM
          (orbitRepresentative m s hs mu O₀) CM hCM mu
          (orbitRepresentative_isSquareIntegrable m s hs mu O₀) (Ψ O₀) (hΨ O₀) A x
      · exact rfl
    · rw [finsum_eq_if]
      split_ifs
      · exact unitaryOrbitPairingTensor_eq_zero (decomposition p) (isClosed_radical p) νM
          (orbitRepresentative m s hs mu O₀) CM hCM mu
          (orbitRepresentative_isSquareIntegrable m s hs mu O₀) A.val (Ψ O₀) y x hA
          fun h => hy (Subtype.ext h)
      · rfl
  · refine (finsum_mem_congr rfl fun y _ => ?_).trans (finsum_mem_zero _)
    refine unitaryOrbitPairingTensor_eq_zero (decomposition p) (isClosed_radical p) νM
      (orbitRepresentative m s hs mu O₀) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu O₀) A.val (Ψ O₀) y x hA fun h => hO ?_
    rw [← mk_orbitClassBase_orbit m s hs mu O₀ y, ← mk_orbitClassBase_orbit m s hs mu O'
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit νM (orbitRepresentative m s hs mu O')
        CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A), h]
    rfl

/-- Multiplying a smooth function on a finite torus by a constant keeps it smooth. -/
theorem isSmoothFiniteTorusFunction_const_mul {J : Type*} [Fintype J] {f : (J → Circle) → ℂ}
    (c : ℂ) (hf : IsSmoothFiniteTorusFunction f) : IsSmoothFiniteTorusFunction fun z => c * f z :=
  contDiff_const.mul hf

local instance leviFourierParabolicLC (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

local instance leviFourierSecondCountable (p : SemistandardSpectralIndex i) :
    SecondCountableTopology (levi p) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi p : Set (rationalPoints G))

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Fourier transform of a finite sum of orbit wave packets on the literal Levi.** Let
`Ψ_O ∈ C^∞(O)` be smooth coherent orbit sections, `(O_w)_{w ∈ W}` a finite family of orbits of
`M`, `x` a pair of points of `G`, `γ ∈ ℂ`, and let `f ∈ C(M)` be
`f(y) = γ ∑_{w ∈ W} ∫_{O_w} c_{Ψ_{O_w}}(ω)(x)(y) dω`, where `c` is the Levi coefficient
`unitaryOrbitLeviCoefficient` and `dω` the normalized orbit measure. Let `A` be a member of the
orbit `O'`. For a Haar measure `μ_A` on `A_M` with `μ_A(A_M ∩ M¹) < ∞`, compatible with the
Haar measure of `M` and the quotient measure `mu` of `M/A_M`, the Fourier transform of `f` at
`A` with the formal degree of `A` is
`μ_A(A_M ∩ M¹) γ ∑_{w ∈ W, O_w = O'} Ψ_{O'}(A)(x)`. This is the case `M = G` of the proof of
Waldspurger's Proposition VII.2.1, applied on the Levi. -/
theorem coefficientFourierTransform_leviOrbitSum [mu.IsInvInvariant]
    [Nonempty (CompactOpenSubgroup 𝐌)]
    [MeasurableSpace (LeftQuotient CM)] [BorelSpace (LeftQuotient CM)]
    {μA : Measure CM} [SFinite μA] [μA.IsMulLeftInvariant] [μA.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μA]
    (hfin : μA (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌)) < ∞)
    {μG : Measure 𝐌} [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    [μG.IsMulRightInvariant] [μG.IsInvInvariant] {nuQ : Measure (LeftQuotient CM)}
    (hν : IsCompatible CM μG μA nuQ) (hνμ : nuQ.map (normalLeftQuotientHomeomorph CM) = mu)
    (d : CompactData p)
    (Ψ : ∀ O : OrbitClass m s hs mu, smoothOrbitSections m d (orbitRepresentative m s hs mu O))
    {Idx : Type*} (W : Finset Idx) (Ow : Idx → OrbitClass m s hs mu)
    (O' : OrbitClass m s hs mu)
    (A : UnitaryOrbitRepresentative νM (orbitRepresentative m s hs mu O'))
    (x : rationalPoints G × rationalPoints G) (gam : ℂ)
    {Ξ σ : 𝐌 → ℝ} (hw : L2Weights μG Ξ σ)
    (hT : HasTemperedCoefficients Ξ σ A.val.obj.representation)
    (hΞ : ∀ g, Ξ g⁻¹ = Ξ g) (hσ : ∀ g, σ g⁻¹ = σ g)
    (f : Space Ξ σ)
    (hf : ∀ y, f y = gam * ∑ w ∈ W, ∫ ω, unitaryOrbitLeviCoefficient (decomposition p)
      (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y
        ∂normalizedOrbitMeasure m s hs hindex mu (orbitClassBase m s hs mu (Ow w))) :
    coefficientFourierTransform A.val.obj hw A.val.property.2 hT hΞ hσ
        (semistandardOrbitFormalDegree p m d (orbitRepresentative m s hs mu O') CM hCM mu
          (orbitRepresentative_isSquareIntegrable m s hs mu O') A) f =
      (((μA (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌))).toReal : ℂ) * gam) •
        ∑ w ∈ W, if Ow w = O' then semistandardCoefficientEval ((Ψ O').val A) x else 0 := by
  have hcof := compactOpenCofinal p d
  have : LocallyCompactSpace 𝐌 :=
    (isClosed_rationalPoint_subgroup F p.levi m.inclusion m.represents m.closed).locallyCompactSpace
  have hsqA := unitaryOrbitRepresentative_isDiscreteSeries νM (orbitRepresentative m s hs mu O')
    CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A
  obtain ⟨eta, heta⟩ : ∃ eta : CM →* Circle, discreteSeriesCentralRestriction CM hCM mu CM hCM
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit νM (orbitRepresentative m s hs mu O')
        CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A).val = eta :=
    ⟨_, rfl⟩
  have hetac : Continuous eta := heta ▸ continuous_discreteSeriesCentralRestriction _ _ _ _ _ _
  have hη : Measurable fun a => ((eta a : Circle) : ℂ) :=
    (continuous_subtype_val.comp hetac).measurable
  have hPη : ∀ (a : CM) (v : A.val.obj), A.val.obj.representation a v = (eta a : ℂ) • v := by
    intro a v
    rw [← heta]
    exact discreteSeriesUnitaryCentralCharacter_acts CM hCM mu A.val hsqA
      (Subgroup.inclusion hCM a) v
  let b : InvariantPositiveForm A.val.obj.representation :=
    Classical.choice (isUnitarizable_of_isSquareIntegrableModCentralSubgroup CM hCM mu hcof hsqA)
  have hdpos := representationFormalDegree_pos CM hCM mu hcof hsqA A.val.property.1
  have hdeg : semistandardOrbitFormalDegree p m d (orbitRepresentative m s hs mu O') CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu O') A =
      formalDegree CM hCM mu (χ := Circle.toUnits.comp eta) hPη hcof hsqA A.val.property.1 :=
    representationFormalDegree_eq_formalDegree CM hCM mu hcof (χ := Circle.toUnits.comp eta) hPη
      hsqA A.val.property.1
  -- the twist law, finiteness, continuity and smoothness on each orbit
  have hcc : ∀ w χ (a : CM), ((discreteSeriesCentralRestriction CM hCM mu CM hCM
      (discreteSeriesOrbitMap CM hCM mu νM (orbitClassBase m s hs mu (Ow w)) χ).val a : Circle) :
        ℂ) = ((χ.val (a : 𝐌) : ℂˣ) : ℂ) *
          (discreteSeriesCentralRestriction CM hCM mu CM hCM (orbitClassBase m s hs mu (Ow w)) a :
            ℂ) :=
    fun w χ a => splitCentralCharacter_orbitMap m s hs mu (orbitClassBase m s hs mu (Ow w)) χ a
  have hS : ∀ w, {ω : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu (Ow w)) |
      discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val = eta}.Finite :=
    fun w => finite_setOf_orbitCentral_eq m s hs hindex mu (orbitClassBase m s hs mu (Ow w))
      (fun ω => discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val)
      (discreteSeriesCentralRestriction CM hCM mu CM hCM (orbitClassBase m s hs mu (Ow w)))
      eta (hcc w)
  have hΦ : ∀ w (y : 𝐌), Continuous fun ω :
      discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu (Ow w)) =>
        gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y :=
    fun w y => continuous_const.mul (continuous_unitaryOrbitLeviCoefficient (decomposition p)
      (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) d.compact (isClosed_parabolic p)
      d.isCompact m.continuous_normCharacters d.projection_continuous d.factorization
      m.unitaryCoordinates.toMulEquiv m.unitaryCoordinates_hasLaurent
      m.unitaryCoordinates.continuous (Ψ (Ow w)) x y)
  have hsmooth : ∀ w (y : 𝐌), IsSmoothFiniteTorusFunction fun z =>
      gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val
        (discreteSeriesOrbitMap CM hCM mu νM (orbitClassBase m s hs mu (Ow w))
          (m.unitaryCoordinates.symm z)) x y :=
    fun w y => isSmoothFiniteTorusFunction_const_mul gam
      (isSmoothFiniteTorusFunction_unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) d.compact
        (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
        d.factorization m.unitaryCoordinates.toMulEquiv m.unitaryCoordinates_hasLaurent
        (Ψ (Ow w)) x y)
  have hint : ∀ w (y : 𝐌), Integrable (orbitInversionIntegrand m s hs hindex mu
      (orbitClassBase m s hs mu (Ow w))
      (fun ω => discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val) eta
      fun ω => gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y) μA :=
    fun w y => integrable_orbitInversionIntegrand m s hs hindex mu
      (orbitClassBase m s hs mu (Ow w)) μA hfin _ _ _
      (continuous_discreteSeriesCentralRestriction _ _ _ _ _ _) hetac (hcc w) (hΦ w y)
      (hsmooth w y)
  have hinv : ∀ w (y : 𝐌), ∫ a, orbitInversionIntegrand m s hs hindex mu
      (orbitClassBase m s hs mu (Ow w))
      (fun ω => discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val) eta
      (fun ω => gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y) a ∂μA =
      ((μA (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌))).toReal : ℂ) *
        ∑ᶠ ω ∈ {ω : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu (Ow w)) |
          discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val = eta}, gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y :=
    fun w y => integral_orbitInversionIntegrand_eq_finsum m s hs hindex mu
      (orbitClassBase m s hs mu (Ow w)) μA _ _ _ (hcc w) (hΦ w y) (hint w y)
  -- the central characters and the decomposition of `f`
  have he : ∀ w (ω : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu (Ow w)))
      (a : CM) (y : 𝐌), gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x ((a : 𝐌) * y) =
        ((discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val a : Circle) : ℂ) *
          (gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y) := by
    intro w ω a y
    rw [unitaryOrbitLeviCoefficient_central_mul, mul_left_comm]
  have hf' : ∀ y, f y = ∑ w ∈ W, ∫ ω, gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y
      ∂normalizedOrbitMeasure m s hs hindex mu (orbitClassBase m s hs mu (Ow w)) := by
    intro y
    rw [hf y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => (integral_const_mul gam _).symm
  -- the pairings of the orbit Levi coefficients
  have hsmul : ∀ (ψ' τ : CoefficientTensor A.val.obj),
      (coefficientTensorInvariantForm A.val.obj hcof A.val.property.2 b).inner ψ' (gam • τ) =
        gam * (coefficientTensorInvariantForm A.val.obj hcof A.val.property.2 b).inner ψ' τ :=
    fun ψ' τ => Langlands.CountableDual.inner_smul_right
      (coefficientTensorInvariantForm A.val.obj hcof A.val.property.2 b).toInnerProductCore ψ' τ gam
  have hpair : ∀ w ∈ W, ∀ ω ∈ {ω : discreteSeriesOrbit CM hCM mu νM
      (orbitClassBase m s hs mu (Ow w)) |
        discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val = eta},
      ∀ ψ' : CoefficientTensor A.val.obj,
      Integrable (fun q : LeftQuotient CM =>
        conj (coefficientTensorMap A.val.obj ψ' q.out) * (gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x q.out)) nuQ ∧
      ∫ q, conj (coefficientTensorMap A.val.obj ψ' q.out) * (gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x q.out) ∂nuQ =
        ((semistandardOrbitFormalDegree p m d (orbitRepresentative m s hs mu O') CM hCM mu
          (orbitRepresentative_isSquareIntegrable m s hs mu O') A : ℝ) : ℂ)⁻¹ *
          (coefficientTensorInvariantForm A.val.obj CompactOpenSubgroup.cofinal
            A.val.property.2 b).inner ψ'
            (gam • unitaryOrbitPairingTensor (decomposition p) (isClosed_radical p) νM
              (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
              (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) A.val (Ψ (Ow w)).val
              ω x) := by
    intro w _ ω hω ψ'
    obtain ⟨hI, hE⟩ := unitaryOrbitLeviCoefficient_pairing (decomposition p)
      (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) A.val hcof hνμ hPη hsqA b
      (Ψ (Ow w)).val ω hω x ψ'
    have hfun : (fun q : LeftQuotient CM =>
        conj (coefficientTensorMap A.val.obj ψ' q.out) * (gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x q.out)) =
        fun q => gam * (conj (coefficientTensorMap A.val.obj ψ' q.out) * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x q.out) :=
      funext fun q => mul_left_comm _ _ _
    rw [hfun]
    refine ⟨hI.const_mul gam, (integral_const_mul gam _).trans ?_⟩
    rw [hE, ← hdeg, hsmul]
    ring
  have key := coefficientFourierTransform_eq_smul_sum_finsum (isClosed_splitCenter m s hs)
    (fun w => normalizedOrbitMeasure m s hs hindex mu (orbitClassBase m s hs mu (Ow w)))
    hCM hν A.val.obj hw A.val.property.2 hT hΞ hσ b hdpos.ne' hη hPη W
    (e := fun w ω y => gam * unitaryOrbitLeviCoefficient (decomposition p)
        (isClosed_radical p) νM (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) (Ψ (Ow w)).val ω x y)
    (cc := fun w ω => discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val)
    he f hf' hS (fun w _ y => hint w y) (fun w _ y => hinv w y)
    (fun w ω => gam • unitaryOrbitPairingTensor (decomposition p) (isClosed_radical p) νM
      (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
      (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) A.val (Ψ (Ow w)).val ω x)
    hpair
  refine key.trans ?_
  subst heta
  have hsum : ∀ w, ∑ᶠ ω ∈ {ω : discreteSeriesOrbit CM hCM mu νM (orbitClassBase m s hs mu (Ow w)) |
      discreteSeriesCentralRestriction CM hCM mu CM hCM ω.val =
        discreteSeriesCentralRestriction CM hCM mu CM hCM
          (unitaryOrbitRepresentativeDiscreteSeriesOrbit νM (orbitRepresentative m s hs mu O')
            CM hCM mu (orbitRepresentative_isSquareIntegrable m s hs mu O') A).val},
      gam • unitaryOrbitPairingTensor (decomposition p) (isClosed_radical p) νM
        (orbitRepresentative m s hs mu (Ow w)) CM hCM mu
        (orbitRepresentative_isSquareIntegrable m s hs mu (Ow w)) A.val (Ψ (Ow w)).val ω x =
      gam • if Ow w = O' then semistandardCoefficientEval ((Ψ O').val A) x else 0 := by
    intro w
    rw [← smul_finsum_mem (hS w), finsum_unitaryOrbitPairingTensor m s hs mu
      (fun O => (Ψ O).val) (fun O => (Ψ O).property.1) (Ow w) O' A x]
  rw [mul_smul, Finset.smul_sum (r := gam)]
  exact congrArg _ (Finset.sum_congr rfl fun w _ => hsum w)

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure
