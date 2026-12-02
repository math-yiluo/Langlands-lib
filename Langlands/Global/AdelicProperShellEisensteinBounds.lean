import Langlands.Global.AdelicWeakShellEisensteinRemainder
import Langlands.Global.AdelicProperShellRemainderBounds
import Langlands.Global.ImaginaryAxisCoordinates
import Langlands.Global.AdelicCharacterParameterEquivalences
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Proper shell differences for an Eisenstein series and a test form

In the proof of Lemma 7.2 of P. Delorme, *On the spectral theorem of Langlands* (Advances in
Mathematics 426 (2023), journal pp. 26–30), the integral over the shell of every proper standard
parabolic `Q` of `E(λ) conj Φ` is compared with the integral of the product of the weak constant
terms along `Q` ((7.22), journal p. 28), and the latter with `J_Q(T, λ)` by the induction
hypothesis for `M_Q` (journal pp. 28–29). The predicate `HasProperShellDifferenceBounds` of
`Langlands.Global.AdelicProperShellComparableIncrements` records the outcome for all proper
shells at once: on every bounded set of parameters, the shell integral minus the weighted
relative face integrals decays exponentially, uniformly over the proper indices. There the shell
integral of `Q` is `presentedCharacteristicShellIntegral`, taken over the lifted shell in
`P_Q(F) \ G(𝔸)¹` against its quotient Haar measure.

This module proves `HasProperShellDifferenceBounds` for the Eisenstein series of a
square-integrable inducing form at imaginary parameters and a test form `Φ`, for the integrand
`u x · conj v`:

* for every proper standard index `J` with `J` nonempty, `weakShellRemainderDataOfEisenstein`
  (module `Langlands.Global.AdelicWeakShellEisensteinRemainder`) gives weak constant terms
  `ψ J x`, an open dense set `Good J` of parameters, a threshold `Rl J` and the weak remainder
  data `HasWeakShellRemainderData` for the shell of `J`; its Haar scalars and its lower
  coordinates are constructed here;
* `U` is the intersection of the finitely many sets `Good J` (open and dense) and the threshold is
  `∑ J, |Rl J|`; the hypotheses on the pairs and the conclusion concern an arbitrary subset `W` of
  `U`;
* the weak remainder data of the shell of the minimal standard parabolic (index `fam.bot`) are a
  hypothesis;
* `properShellRemainderBounds` (module `Langlands.Global.AdelicProperShellRemainderBounds`)
  concludes.

The statement `ProperShellDifferenceBoundsOfEisensteinStatement` (proved by
`properShellDifferenceBoundsOfEisenstein`) is conditional. It assumes
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
and `EisensteinImaginaryContinuationStatement`, the truncation estimate for every proper Levi
factor `M_J` with `J` nonempty (the induction hypothesis), and, for the parameters of `W`, the
weak pairing expansions of the ambient pairs, their regularity, the orthogonality of the sliced
remainders, the weak remainder data of the minimal shell and the pointwise bounds of type (7.17),
(7.18) on the other proper shells. It does not prove these. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

private local instance propEisAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance propEisAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance propEisFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance propEisMonoSplit (Q : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily Q).i.hom.hom.left :=
  (fam.intrinsicStandardFamily Q).maximalSplit.isSplitSubtorus.mono
private local instance propEisFintypeWeyl (Q : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily Q).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily Q).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily Q).maximalSplit)
private local instance propEisMonoRoot (Q : StandardIndex F G fam.i fam.ν)
    (L : StandardIndex F (fam.M Q) (fam.intrinsicStandardFamily Q).i
      (fam.intrinsicStandardFamily Q).ν) :
    Mono (CommGroupScheme.groupHom ((fam.intrinsicStandardFamily Q).f L)).hom.hom.left :=
  (⟨⟨(fam.intrinsicStandardFamily Q).T, (fam.intrinsicStandardFamily Q).i,
    (fam.intrinsicStandardFamily Q).ν, L.val, (fam.intrinsicStandardFamily Q).f L⟩,
    (fam.intrinsicStandardFamily Q).isCompatible L⟩ :
    ParabolicRootPresentation ((fam.intrinsicStandardFamily Q).p L)
      ((fam.intrinsicStandardFamily Q).l L) ((fam.intrinsicStandardFamily Q).a L)).mono_groupHom_f

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "T" => fam.T
local notation "low[" J "]" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL[" J "]" => StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
  (fam.intrinsicStandardFamily J).ν
set_option quotPrecheck false in
local notation "KM[" J "]" => K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM[" J "]" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM[" J "]" => fam.leviSmooth J
local notation "hcM[" J "]" => adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)
local notation "QG" => NormOneRationalQuotient F G
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

/-- **Proper shell differences for an Eisenstein series and a test form** (Delorme 2023, proof of
Lemma 7.2, journal pp. 27–29). Assume the statements
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`,
`EisensteinImaginaryContinuationStatement`; a closed matrix embedding `rho` with `0 < N`; `K`
maximal compact, with maximal compact inverse images in the standard Levi factors;
`IsRationalCovering C`; Iwasawa coverage `hKM J` of the inverse image of `K` in every standard
Levi factor `M_J`; a Haar weight `vol`; a base point `T₀` such that for every proper nonempty
standard index `J` there are rationally covering compact factors `CM` of `M_J` and a Haar weight
`volM` for which the truncation estimate for `M_J` holds at the lower cutoff of `T₀`; a
square-integrable inducing form `φ` of `P_P` with a root presentation `r` and a continued family
`E` on a domain `DE` containing the imaginary parameters, equal to the Eisenstein series of `φ`
on a regular region; real coordinates `eI` of the real parameters of `P_P` and `eT` of `V T`; and
a logarithmically square-integrable automorphic form `Φ` with weak constant terms `ψΦ J` along
`P_J` for the proper nonempty `J`.

The conclusion provides weak constant terms `ψ J x` of `E (i eI x)` along `P_J` for the proper
nonempty `J`, an open dense set `U` of parameters and a threshold `Rl` such that, for every
`R₀ ≥ Rl` with `α(T₀) ≤ R₀` for all simple relative roots `α`, every subset `W ⊆ U`, all
measurable functions `u x`, `v` on `G(F) \ G(𝔸)¹` and all data `data x I`: if for `x ∈ W` the
data are weak pairing expansions of `(E (i eI x), Φ)` and regular, the sliced remainders of the
finite-twist decompositions of the weak constant terms of `E (i eI x)` along `P_I`, `I ≤ J`, are
orthogonal along the lower indices of every proper nonempty `J` (`IsSquareIntegrableOrthogonal`
in the family `low[J]` of `M_J` with compact subgroup `KM[J]`, for fixed slice parameters: the
pairings with the square-integrable inducing forms, integrated over `KM[J]` times the norm-one
rational Levi quotient for the product of Haar probability and quotient Haar measure, converge
absolutely and vanish), the shell of `fam.bot` has weak remainder data on every bounded subset
of `W`, and for every `δ > 0`, bounded `B₀ ⊆ W` and proper
nonempty `J` there are `Mb, εb > 0` and `p` such that at every point `g` of the shell of `J`, with
`w = ‖δ_{P_0}^{1/2}(g)‖`, `‖u x [g]‖, ‖v [g]‖ ≤ w Mb (1 + ‖t‖)^p` and
`‖u x [g] - ψ J x g‖, ‖v [g] - ψΦ J g‖ ≤ w Mb e^{-εb ‖t‖}`, then
`fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * conj (v q)) data W`.
Its shell integrals are `presentedCharacteristicShellIntegral`: integrals over the lifted shells in
`P_Q(F) \ G(𝔸)¹`, against the quotient Haar measure there, of the integrand pulled back along the
projection to `G(F) \ G(𝔸)¹`. The hypotheses on the pairing data, their regularity, the
orthogonality of the sliced remainders, the minimal-shell data and the pointwise bounds are
required only for `x ∈ W` (or on bounded subsets of `W`), and the conclusion concerns `W`; the
measurability of `u x` is required for every `x`. So `W` may be a smaller set on which the data
are given, for instance the intersection of `U` with another parameter region. -/
def ProperShellDifferenceBoundsOfEisensteinStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  EisensteinWeakBruhatConstantTermStatement →
  EisensteinImaginaryContinuationStatement →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ L : Idx, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  IsRationalCovering C →
  ∀ (hKM : ∀ J : Idx, IsIwasawaCompact ((low[J]).p (low[J]).bot) (KM[J]))
    {vol : Idx → ℝ}, fam.IsTruncationHaarWeight hK vol →
  ∀ T₀ : V T,
  (∀ J : Idx, J ≠ fam.top → J.val.Nonempty →
    ∃ (CM : CompactFactors F (fam.M J) (Standard.unipotentScheme (low[J]).i (low[J]).ν ∅)
        (Standard.leviScheme (low[J]).i (low[J]).ν ∅)) (volM : IdxL[J] → ℝ),
      IsRationalCovering CM ∧ (low[J]).IsTruncationHaarWeight (hKM J) volM ∧
      (low[J]).TruncationEstimateAtStatement (hKM J) CM
        (fam.intrinsicLeviTruncationParameter J T₀) volM) →
  ∀ (P : Idx) (φ : Fun), IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F (fam.P P) → Fun)
    (DE : Set (ComplexCharacterParameter F (fam.P P))),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n m : ℕ} (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P))
    (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (Φ : Fun) (ψΦ : Idx → Fun),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    (∀ J : Idx, J ≠ fam.top → J.val.Nonempty → fam.IsWeakConstantTerm hsmooth Kinf rho J Φ (ψΦ J)) →
  ∃ (ψ : Idx → (Fin n → ℝ) → Fun) (U : Set (Fin n → ℝ)) (Rl : ℝ),
    IsOpen U ∧ Dense U ∧
    (∀ J : Idx, J ≠ fam.top → J.val.Nonempty → ∀ x, fam.IsWeakConstantTerm hsmooth Kinf rho J
      (E (imaginaryParameter F (fam.P P) (eI x))) (ψ J x)) ∧
    ∀ R₀ : ℝ, Rl ≤ R₀ → (∀ α ∈ Δ, eval T α T₀ ≤ R₀) → ∀ W ⊆ U,
    ∀ (u : (Fin n → ℝ) → QG → ℂ) (v : QG → ℂ)
      (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I),
      (∀ x, Measurable (u x)) → Measurable v →
      (∀ x ∈ W, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
        (E (imaginaryParameter F (fam.P P) (eI x))) Φ (data x)) →
      (∀ x ∈ W, ∀ I : Idx, (data x I).IsRegular) →
      (∀ J : Idx, J ≠ fam.top → J.val.Nonempty → ∀ x ∈ W, ∀ (I : Idx) (hI : I ≤ J) (EI : Fun)
          (s : Finset (ComplexCharacterParameter F (fam.P I)))
          (φI : ComplexCharacterParameter F (fam.P I) → Fun),
        fam.IsWeakConstantTerm hsmooth Kinf rho I (E (imaginaryParameter F (fam.P P) (eI x))) EI →
        fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc
          (fam.isIwasawaCompact_index hK I) EI s φI →
        ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
          (low[J]).IsSquareIntegrableOrthogonal (KM[J])
            ((low[J]).isIwasawaCompact_index (hKM J) (fam.intrinsicStandardIndex J I hI)).isCompact
            (rhoM[J]) (hsM[J]) (hcM[J]) (fam.intrinsicStandardIndex J I hI)
            (fam.normalizedRelativeLeviSlice y k
              (EI - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φI lam) lam))) →
      (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ W, Bornology.IsBounded B₀ →
        fam.HasWeakShellRemainderData hK C eT fam.bot T₀ R₀ vol u v data δ B₀) →
      (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ W, Bornology.IsBounded B₀ →
        ∀ J : Idx, J ≠ fam.top → J.val.Nonempty →
        ∃ (Mb εb : ℝ) (p : ℕ), 0 < Mb ∧ 0 < εb ∧
          ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
            fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
            ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
              ‖u x (LeftCosetSpace.mk ΓG g)‖ ≤
                  ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
                ‖v (LeftCosetSpace.mk ΓG g)‖ ≤
                  ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
                ‖u x (LeftCosetSpace.mk ΓG g) - ψ J x g.val‖ ≤
                  ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖))) ∧
                ‖v (LeftCosetSpace.mk ΓG g) - ψΦ J g.val‖ ≤
                  ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) →
      fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * star (v q)) data W

/-- Haar scalars for the nested Levi isomorphisms: for every `I ≤ J` the isomorphism of norm-one
points from the Levi factor of the index of `I` in `M_J` to `M_I` carries Haar measure to a
multiple of Haar measure (`haarScalarFactor` of the image of a Haar measure, which is again a
regular Haar measure). -/
private theorem propEis_exists_haarScalars (J : Idx) :
    ∃ sc : Idx → ℝ≥0, ∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low[J]).M (fam.intrinsicStandardIndex J I hI))))
        ((sc I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I)))) := by
  classical
  refine ⟨fun I => if hI : I ≤ J then
      Measure.haarScalarFactor
        (Measure.map (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)) Measure.haar)
        Measure.haar
    else 0, fun I hI => ?_⟩
  let u := normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)
  let mS : Measure (normOneSubgroup F ((low[J]).M (fam.intrinsicStandardIndex J I hI))) :=
    Measure.haar
  let mT : Measure (normOneSubgroup F (fam.M I)) := Measure.haar
  let mm := Measure.map u mS
  let : mm.IsHaarMeasure := u.isHaarMeasure_map mS
  let : mm.Regular := Measure.Regular.map u.toHomeomorph
  have hscalar : mm = Measure.haarScalarFactor mm mT • mT :=
    Measure.isMulLeftInvariant_eq_smul_of_regular mm mT
  refine ⟨u.continuous.measurable, ?_⟩
  simp only [hI, ↓reduceDIte]
  exact hscalar.trans (ENNReal.smul_def _ _)

omit [NumberField F] in
/-- Real and complex coordinates of the parameter spaces of the lower standard parabolics, in
which the imaginary parameters are the slice `z ↦ i z`. -/
private theorem propEis_exists_lowerCoordinates (J : Idx) :
    ∃ (nL : IdxL[J] → ℕ)
      (eL : ∀ L : IdxL[J], (Fin (nL L) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((low[J]).P L))
      (ecL : ∀ L : IdxL[J], (Fin (nL L) → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F ((low[J]).P L)),
      ∀ (L : IdxL[J]) (z : Fin (nL L) → ℝ),
        ecL L (fun i => (z i : ℂ) * Complex.I) =
          imaginaryParameter F ((low[J]).P L) (eL L z) := by
  have hfin (L : IdxL[J]) :
      FiniteDimensional ℝ (ℝ ⊗[ℤ] GroupScheme.rationalCharacters ((low[J]).P L)) := by
    have := (low[J]).affineP L
    have : Module.Finite ℤ (GroupScheme.rationalCharacters ((low[J]).P L)) :=
      ((low[J]).isCompatible L).parabolic.finite_rationalCharacters (low[J]).connectedReductive
    infer_instance
  refine ⟨fun L => Module.finrank ℝ (ℝ ⊗[ℤ] GroupScheme.rationalCharacters ((low[J]).P L)),
    fun L => @ImaginaryAxis.realCoordinates _ _ (hfin L),
    fun L => @ImaginaryAxis.complexCoordinates _ _ (hfin L), fun L z => ?_⟩
  have hz : (fun i => (z i : ℂ) * Complex.I) = ImaginaryAxis.imaginarySlice z :=
    funext fun i => mul_comm _ _
  rw [hz]
  exact @ImaginaryAxis.complexCoordinates_imaginarySlice _ _ (hfin L) z

omit [NumberField F] in
/-- Coordinates of the real character dual of the top parabolic of a lower family. -/
private theorem propEis_exists_dualCoordinates (J : Idx) :
    ∃ nZ : ℕ, Nonempty (RealCharacterDual F ((low[J]).P (low[J]).top) ≃ₗ[ℝ] (Fin nZ → ℝ)) := by
  have := (low[J]).affineP (low[J]).top
  have : Module.Finite ℤ (GroupScheme.rationalCharacters ((low[J]).P (low[J]).top)) :=
    ((low[J]).isCompatible (low[J]).top).parabolic.finite_rationalCharacters
      (low[J]).connectedReductive
  have hfin : FiniteDimensional ℝ (RealCharacterParameter F ((low[J]).P (low[J]).top)) :=
    inferInstance
  have : Module.Free ℝ (RealCharacterParameter F ((low[J]).P (low[J]).top)) :=
    Module.Free.of_divisionRing ℝ _
  exact ⟨_, ⟨realCharacterDualEquivParameterDual.trans
    (Module.finBasis ℝ (RealCharacterParameter F ((low[J]).P (low[J]).top))).dualBasis.equivFun⟩⟩

set_option maxHeartbeats 1600000 in
/-- For every proper nonempty `J`, apply `weakShellRemainderDataOfEisenstein` with the Haar scalars
and coordinates of the private lemmas above; choose its witnesses; take `U` the intersection of
the sets `Good J` and the threshold `∑ J, |Rl J|`; and conclude by `properShellRemainderBounds`,
using the hypothesis on the minimal shell for the empty index. -/
theorem properShellDifferenceBoundsOfEisenstein :
    fam.ProperShellDifferenceBoundsOfEisensteinStatement hK C rho hsmooth hcalc := by
  classical
  intro hExp hWB hCont hN hrho hMax hMaxL hcov hKM vol hvol T₀ hlow P φ hφ hKP r _ _ _ hA hT E DE
    hDE hEmer hEreg n m eI eT Φ ψΦ hΦ hψΦ
  have hJdata : ∀ J : Idx, J ≠ fam.top → J.val.Nonempty →
      ∃ (ψ : (Fin n → ℝ) → Fun) (Good : Set (Fin n → ℝ)) (Rl : ℝ),
        IsOpen Good ∧ Dense Good ∧
        (∀ x, fam.IsWeakConstantTerm hsmooth Kinf rho J
          (E (imaginaryParameter F (fam.P P) (eI x))) (ψ x)) ∧
        ∀ (R₀ δ : ℝ), Rl ≤ R₀ → (∀ α ∈ Δ, eval T α T₀ ≤ R₀) → 0 < δ →
        ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ → B₀ ⊆ Good →
        ∀ (u : (Fin n → ℝ) → QG → ℂ) (v : QG → ℂ)
          (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I),
          (∀ x ∈ B₀, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
            (E (imaginaryParameter F (fam.P P) (eI x))) Φ (data x)) →
          (∀ x ∈ B₀, ∀ I : Idx, I ≤ J → (data x I).IsRegular) →
          (∀ x ∈ B₀, ∀ (I : Idx) (hI : I ≤ J) (EI : Fun)
              (s : Finset (ComplexCharacterParameter F (fam.P I)))
              (φI : ComplexCharacterParameter F (fam.P I) → Fun),
            fam.IsWeakConstantTerm hsmooth Kinf rho I
              (E (imaginaryParameter F (fam.P P) (eI x))) EI →
            fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc
              (fam.isIwasawaCompact_index hK I) EI s φI →
            ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
              (low[J]).IsSquareIntegrableOrthogonal (KM[J])
                ((low[J]).isIwasawaCompact_index (hKM J)
                  (fam.intrinsicStandardIndex J I hI)).isCompact
                (rhoM[J]) (hsM[J]) (hcM[J]) (fam.intrinsicStandardIndex J I hI)
                (fam.normalizedRelativeLeviSlice y k
                  (EI - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φI lam) lam))) →
          (∃ (Mb εb : ℝ) (p : ℕ), 0 < Mb ∧ 0 < εb ∧
            ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
              fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
              ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
                ‖u x (LeftCosetSpace.mk ΓG g)‖ ≤
                    ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
                  ‖v (LeftCosetSpace.mk ΓG g)‖ ≤
                    ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
                  ‖u x (LeftCosetSpace.mk ΓG g) - ψ x g.val‖ ≤
                    ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖))) ∧
                  ‖v (LeftCosetSpace.mk ΓG g) - ψΦ J g.val‖ ≤
                    ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) →
          fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀ := by
    intro J hJtop hJne
    obtain ⟨CM, volM, hCM, hvolM, hlowEst⟩ := hlow J hJtop hJne
    obtain ⟨sc, hsc⟩ := fam.propEis_exists_haarScalars J
    obtain ⟨nL, eL, ecL, hecL⟩ := fam.propEis_exists_lowerCoordinates J
    obtain ⟨nZ, ⟨eZ⟩⟩ := fam.propEis_exists_dualCoordinates J
    exact fam.weakShellRemainderDataOfEisenstein J hK C rho hsmooth hcalc hExp hWB hCont hN hrho
      hMax hMaxL hJne hcov (hKM J) CM hCM hvol hvolM T₀ hlowEst sc hsc P φ hφ hKP r hA hT E DE
      hDE hEmer hEreg eI eL ecL hecL eT eZ Φ (ψΦ J) hΦ (hψΦ J hJtop hJne)
  choose! ψ Good Rl hopen hdense hψ hmodel using hJdata
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  let S := {J : Idx // J ≠ fam.top ∧ J.val.Nonempty}
  let U : Set (Fin n → ℝ) := ⋂ J : S, Good J.val
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun J => hopen J.val J.2.1 J.2.2
  have hUdense : Dense U :=
    dense_iInter_of_isOpen (fun J => hopen J.val J.2.1 J.2.2) fun J => hdense J.val J.2.1 J.2.2
  have hUsub (J : Idx) (h1 : J ≠ fam.top) (h2 : J.val.Nonempty) : U ⊆ Good J :=
    iInter_subset (fun J : S => Good J.val) ⟨J, h1, h2⟩
  let RlTot : ℝ := ∑ J : Idx, |Rl J|
  have hRl (J : Idx) : Rl J ≤ RlTot :=
    (le_abs_self _).trans (Finset.single_le_sum (fun J _ => abs_nonneg (Rl J)) (Finset.mem_univ J))
  refine ⟨ψ, U, RlTot, hUopen, hUdense, hψ, ?_⟩
  intro R₀ hR₀ hT₀ W hWU u v data hu hv hexp hreg horth hbot hpt
  refine fam.properShellRemainderBounds hK C hcov T₀ eT R₀ vol u v data W hu hv
    fun δ hδ B₀ hB₀ hbd Q hQ => ?_
  by_cases hQe : Q.val.Nonempty
  · exact hmodel Q hQ hQe R₀ δ ((hRl Q).trans hR₀) hT₀ hδ B₀ hbd ((hB₀.trans hWU).trans (hUsub Q hQ hQe)) u v
      data (fun x hx => hexp x (hB₀ hx)) (fun x hx I _ => hreg x (hB₀ hx) I)
      (fun x hx => horth Q hQ hQe x (hB₀ hx)) (hpt δ hδ B₀ hB₀ hbd Q hQ hQe)
  · have hQbot : Q = fam.bot := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hQe)
    subst hQbot
    exact hbot δ hδ B₀ hB₀ hbd

end Langlands.Global.StandardParabolicFamily
