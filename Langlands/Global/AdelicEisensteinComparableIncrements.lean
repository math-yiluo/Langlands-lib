import Langlands.Global.AdelicProperShellEisensteinBounds
import Langlands.Global.AdelicDenseComparableIncrements
import Langlands.Global.ImaginaryAxisLocalDivision
import Langlands.Global.AdelicWeakConstantTermAssembly
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof

/-! # Comparable increments for an Eisenstein series and a test form

Lemma 7.2 of P. Delorme, *On the spectral theorem of Langlands* (Advances in Mathematics 426
(2023), journal p. 26) bounds the increment `Δ^{T+S} - Δ^T` of the characteristic-to-regularized
discrepancy `Δ^T = Ω^T - ω^T` of an Eisenstein series `E(λ)` and a test form `Φ` by
`C e^{-ε ‖T‖} (1 + ‖Z‖)^k`, uniformly for `λ` in bounded subsets of the regular set. The Library
statement `TruncationAnalyticAssemblyStatement` takes this bound, at the unit central translate
and on bounded subsets of the generic parameter region, as one of its inputs.

This module produces that input from the Library's reduction of the proper shells:

* `properShellDifferenceBoundsOfEisenstein` (module
  `Langlands.Global.AdelicProperShellEisensteinBounds`) gives the bounds
  `HasProperShellDifferenceBounds` of the proper shell differences on every subset `W` of an open
  dense parameter set; here `W` is that set intersected with the generic region;
* `comparableIncrements_of_properShellBounds` (module
  `Langlands.Global.AdelicProperShellComparableIncrements`) turns them into the comparable
  increments on `W`;
* `denseComparableIncrements` (module `Langlands.Global.AdelicDenseComparableIncrements`) extends
  the increments from `W` to the generic region by continuity in the parameter.

The weak constant terms of `Φ` are supplied by
`logSquareIntegrableWeakConstantTermExistence_of_automorphy`, and the measurability of the
integrands by the automorphy of the continued Eisenstein series
(`eisensteinHolomorphyAutomorphy`). The statement `EisensteinComparableIncrementsStatement`
(proved by `eisensteinComparableIncrements`) keeps the hypotheses of
`ProperShellDifferenceBoundsOfEisensteinStatement` (the three stated hypotheses
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement` and
`EisensteinImaginaryContinuationStatement`, the induction
hypothesis, the orthogonality of the sliced remainders, the weak remainder data of the minimal
shell and the pointwise bounds of type (7.17), (7.18)), now required on the generic region, and
weaker forms of the hypotheses of `TruncationAnalyticAssemblyStatement` on the data, the
continuity of the truncated pairing and the holomorphic function `f` (without the density of `D`
and the local hyperplane presentation of `f T`). It does not prove these. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation ImaginaryAxis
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

private local instance eisIncAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance eisIncAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance eisIncFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance eisIncMonoSplit (Q : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily Q).i.hom.hom.left :=
  (fam.intrinsicStandardFamily Q).maximalSplit.isSplitSubtorus.mono
private local instance eisIncFintypeWeyl (Q : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily Q).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily Q).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily Q).maximalSplit)
private local instance eisIncMonoRoot (Q : StandardIndex F G fam.i fam.ν)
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
local notation "QHaar" => normOneRationalQuotientHaarMeasure F G
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

/-- **Comparable increments for an Eisenstein series and a test form** (Delorme 2023, Lemma 7.2,
journal pp. 26–30, in the form of the comparable-increment input of
`TruncationAnalyticAssemblyStatement`). Assume the statements
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`,
`EisensteinImaginaryContinuationStatement`; a closed matrix embedding `rho` with `0 < N`; `K`
maximal compact, with maximal compact inverse images in the standard Levi factors; compact factors
`C` with compact subgroup `K` and `IsRationalCovering C`; Iwasawa coverage `hKM J` of the inverse
image of `K` in every standard Levi factor `M_J`; a Haar weight `vol`; a base point `T₀` such that
for every proper nonempty standard index `J` the truncation estimate for `M_J` holds at the lower
cutoff of `T₀` for rationally covering compact factors and a Haar weight of `M_J`; a
square-integrable inducing form `φ` of `P_P` with a root presentation `r` and a continued family
`E` on a domain `DE` containing the imaginary parameters, equal to the Eisenstein series of `φ`
on a regular region; complex coordinates `ec` and real coordinates `eI` of the parameters of
`P_P` with `ec (i x) = i eI x`, real coordinates `eT` of `V T`; and a logarithmically
square-integrable automorphic form `Φ`.

Then there is `R₁ > 0` such that for every `R₀ ≥ R₁` with `α(T₀) ≤ R₀` for all simple relative
roots `α`, all labels `L`, data `e₀ x`, sets `D` and functions `f` the following holds. Write
`Lm x = ec (i x)`, `U` for the generic region `{x | Lm x ∈ fam.genericParameterRegion P L}`,
`A T x` for the truncated pairing of `E (Lm x)` and `Φ` at the unit central translate, and
`Δt t x = A (eT⁻¹ t) x - f (eT⁻¹ t) (i x)`. Assume that `D` is open with `i⁻¹ D = U`; that for
`x ∈ U` the data `e₀ x` are weak pairing expansions of `(E (Lm x), Φ)` labelled by `L` at `Lm x`;
that for `T` regular above `R₀` the function `A T` is continuous, the integrands are integrable on
the truncation region, `f T` is holomorphic on `D` and `f T (i x)` is the regularized pairing of
`e₀ x` for `x ∈ U`; that the sliced remainders of the finite-twist decompositions of the weak
constant terms of `E (Lm x)` along `P_I`, `I ≤ J`, are orthogonal along the lower indices of every
proper nonempty `J`, for `x ∈ U` (`IsSquareIntegrableOrthogonal` in the family `low[J]` with
compact subgroup `KM[J]`, for fixed slice parameters: the pairings integrated over `KM[J]` times
the norm-one rational Levi quotient converge absolutely and vanish); that the shell of `fam.bot` has weak remainder data for
`u x q = E (Lm x) q̇` and `v q = Φ q̇` (values at the chosen representatives `q̇ = Quotient.out q`)
on every bounded subset of `U`; and that for every `δ > 0`, bounded `B₀ ⊆ U` and proper nonempty
`J` there are `Mb, εb > 0` and `p` such that at every point `g` of the shell of `J`, with
`w = ‖δ_{P_0}^{1/2}(g)‖`, `‖E (Lm x) g‖, ‖Φ g‖ ≤ w Mb (1 + ‖t‖)^p` and
`‖E (Lm x) g - χ g‖, ‖Φ g - χΦ g‖ ≤ w Mb e^{-εb ‖t‖}` for all weak constant terms `χ` of
`E (Lm x)` and `χΦ` of `Φ` along `P_J`. Then for every `δ > 0` and bounded `B₀ ⊆ U` there are
`B ≥ 0` and `ε > 0` with `dist (Δt t x) (Δt (t + s) x) ≤ B e^{-ε ‖t‖}` for `x ∈ B₀`, `t`, `s` in
the sector of margin `δ`, `eT⁻¹ t` regular above `R₀` and `‖s‖ ≤ ‖t‖`. -/
def EisensteinComparableIncrementsStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  EisensteinWeakBruhatConstantTermStatement →
  EisensteinImaginaryContinuationStatement →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ L : Idx, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  C.compactSubgroup = K → IsRationalCovering C →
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
    (E : Param[P] → Fun) (DE : Set Param[P]),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n m : ℕ} (ec : (Fin n → ℂ) ≃ₗ[ℂ] Param[P])
    (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (eI x)) →
  ∀ (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (Φ : Fun),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → (∀ α ∈ Δ, eval T α T₀ ≤ R₀) →
  ∀ (L : ∀ Q : Idx, fam.AffineExponentLabels P Q)
    (e₀ : (Fin n → ℝ) → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
    (D : Set (Fin n → ℂ)) (f : V T → (Fin n → ℂ) → ℂ),
    let Lm (x : Fin n → ℝ) := ec (imaginarySlice x)
    let U := {x | Lm x ∈ fam.genericParameterRegion P L}
    let A (T' : V T) (x : Fin n → ℝ) := fam.truncatedPairing hK C T₀ T' 1 (E (Lm x)) Φ
    let Δt (t : Fin m → ℝ) (x : Fin n → ℝ) :=
      A (eT.symm t) x - f (eT.symm t) (imaginarySlice x)
    IsOpen D → imaginarySlice ⁻¹' D = U →
    (∀ x ∈ U, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (Lm x)) Φ (e₀ x) ∧
      ∀ Q, (e₀ x Q).IsLabelledBy (L Q) (Lm x)) →
    (∀ T', fam.IsRegularTruncationParameter R₀ T' → Continuous (A T') ∧
      ∀ x, IntegrableOn (fam.truncatedPairingIntegrand 1 (E (Lm x)) Φ)
        (fam.truncationRegion hK C T₀ T') QHaar) →
    (∀ T', fam.IsRegularTruncationParameter R₀ T' → DifferentiableOn ℂ (f T') D ∧
      ∀ x ∈ U, f T' (imaginarySlice x) = fam.regularizedPairing vol (e₀ x) T') →
    (∀ J : Idx, J ≠ fam.top → J.val.Nonempty → ∀ x ∈ U, ∀ (I : Idx) (hI : I ≤ J) (EI : Fun)
        (s : Finset (ComplexCharacterParameter F (fam.P I)))
        (φI : ComplexCharacterParameter F (fam.P I) → Fun),
      fam.IsWeakConstantTerm hsmooth Kinf rho I (E (Lm x)) EI →
      fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc
        (fam.isIwasawaCompact_index hK I) EI s φI →
      ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
        (low[J]).IsSquareIntegrableOrthogonal (KM[J])
          ((low[J]).isIwasawaCompact_index (hKM J) (fam.intrinsicStandardIndex J I hI)).isCompact
          (rhoM[J]) (hsM[J]) (hcM[J]) (fam.intrinsicStandardIndex J I hI)
          (fam.normalizedRelativeLeviSlice y k
            (EI - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φI lam) lam))) →
    (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
      fam.HasWeakShellRemainderData hK C eT fam.bot T₀ R₀ vol
        (fun x q => E (Lm x) ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G))
        (fun q => Φ ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G)) e₀ δ B₀) →
    (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
      ∀ J : Idx, J ≠ fam.top → J.val.Nonempty →
      ∃ (Mb εb : ℝ) (p : ℕ), 0 < Mb ∧ 0 < εb ∧
        ∀ x ∈ B₀, ∀ χ χΦ : Fun, fam.IsWeakConstantTerm hsmooth Kinf rho J (E (Lm x)) χ →
          fam.IsWeakConstantTerm hsmooth Kinf rho J Φ χΦ →
        ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
          fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
          ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
            ‖E (Lm x) g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
              ‖Φ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
              ‖E (Lm x) g.val - χ g.val‖ ≤
                ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖))) ∧
              ‖Φ g.val - χΦ g.val‖ ≤
                ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) →
    ∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
      ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ x ∈ B₀,
        ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
          fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
          dist (Δt t x) (Δt (t + s) x) ≤ B * Real.exp (-ε * ‖t‖)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Evaluation at chosen representatives of a continuous function on `G(𝔸)` that is left
invariant under the rational points is continuous on `G(F) \ G(𝔸)¹`. -/
private theorem eisInc_continuous_out {f : Fun} (hf : Continuous f)
    (hinv : ∀ r ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ g : AdelicGroupPoints F G,
      f (r * g) = f g) :
    Continuous fun q : QG =>
      f ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G) := by
  have hq := LeftCosetSpace.isOpenQuotientMap_mk ΓG
  apply hq.isQuotientMap.continuous_iff.mpr
  have heq : ((fun q : QG => f ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G)) ∘
      LeftCosetSpace.mk ΓG) = fun h : normOneSubgroup F G => f h.val := by
    funext h
    refine LeftCosetSpace.out_mk_of_invariant ΓG (fun h : normOneSubgroup F G => f h.val)
      (fun r hr g => ?_) h
    obtain ⟨a, ha⟩ := hr
    exact hinv _ ⟨a, congrArg Subtype.val ha⟩ g.val
  rw [heq]
  exact hf.comp continuous_subtype_val

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The value at the chosen representative of the class of a norm-one point `g` of a function
left invariant under the rational points is the value at `g`. -/
private theorem eisInc_out_mk {f : Fun}
    (hinv : ∀ r ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ g : AdelicGroupPoints F G,
      f (r * g) = f g)
    (g : normOneSubgroup F G) :
    f ((Quotient.out (LeftCosetSpace.mk ΓG g) : normOneSubgroup F G) : AdelicGroupPoints F G) =
      f g.val :=
  LeftCosetSpace.out_mk_of_invariant ΓG (fun h : normOneSubgroup F G => f h.val)
    (fun r hr h => by
      obtain ⟨a, ha⟩ := hr
      exact hinv _ ⟨a, congrArg Subtype.val ha⟩ h.val) g

/-- The central translate by the unit is the identity. -/
private theorem eisInc_centralTranslate_one (f : Fun) :
    fam.centralTranslate (1 : fam.positiveSplitComponent fam.top) f = f := by
  funext g
  change f (g * map F (fam.P fam.top) G (fam.p fam.top) 1) = f g
  rw [map_one, mul_one]

set_option maxHeartbeats 1600000 in
/-- The weak constant terms `ψΦ J` of `Φ` exist
(`logSquareIntegrableWeakConstantTermExistence_of_automorphy`, with the Library's exponent
decomposition and constant-term automorphy). Apply
`properShellDifferenceBoundsOfEisenstein` to obtain `ψ`, an open dense set `Ug` and a threshold
`Rl`, and `comparableIncrements_of_properShellBounds` to obtain a threshold `Rc > 0`; set
`R₁ = max Rc Rl`. The functions `u x q = E (Lm x) q̇` and `v q = Φ q̇` are continuous, hence
measurable, because `E (Lm x)` (by `eisensteinHolomorphyAutomorphy`) and `Φ` are continuous and
left invariant under the rational points; for the same reason `u x [g] = E (Lm x) g` and
`v [g] = Φ g` on norm-one points. With `W = U ∩ Ug`, the proper shell bounds on `W` follow from the
hypotheses (the pointwise bounds instantiated at `χ = ψ J x`, `χΦ = ψΦ J`; regularity of the data
from their labels), and `comparableIncrements_of_properShellBounds` gives the increments on
bounded subsets of `W`, since the truncated pairing integrand at the unit translate is
`u x · conj v`. `U` is open and `Ug` dense, so `U ⊆ closure W`; `Δt t` is continuous on `U`, and
`denseComparableIncrements` concludes. -/
theorem eisensteinComparableIncrements :
    fam.EisensteinComparableIncrementsStatement hK C rho hsmooth hcalc := by
  classical
  intro hExp hWB hCont hN hrho hMax hMaxL hCK hcov hKM vol hvol T₀ hlow P φ hφ hKP r _ _ _ hA hT E
    DE hDE hEmer hEreg n m ec eI hec eT Φ hΦ
  -- Weak constant terms of the test form.
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q₁ Q₂ hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
      Q₂ Q₁ hQP f hf
  have hTest : ∀ Q : Idx, ∃ w, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ w :=
    fun Q => logSquareIntegrableWeakConstantTermExistence_of_automorphy hCTAut hDec F G
      fam.connectedReductive K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q
  choose ψΦ hψΦ using hTest
  -- The proper shell bounds and the comparable increments.
  obtain ⟨ψ, Ug, Rl, hUgo, hUgd, hψ, hbounds⟩ :=
    fam.properShellDifferenceBoundsOfEisenstein hK C rho hsmooth hcalc hExp hWB hCont hN hrho hMax
      hMaxL hcov hKM hvol T₀ hlow P φ hφ hKP r hA hT E DE hDE hEmer hEreg eI eT Φ ψΦ hΦ
      (fun J _ _ => hψΦ J)
  obtain ⟨Rc, hRc, hinc⟩ := fam.comparableIncrements_of_properShellBounds hK C hCK hcov T₀
  refine ⟨max Rc Rl, lt_max_of_lt_left hRc, ?_⟩
  intro R₀ hR₀ hT₀ L e₀ D f Lm U A Δt hDo hDU hexp hcontA hf horth hbot hpt
  have hRcR₀ : Rc ≤ R₀ := (le_max_left _ _).trans hR₀
  have hRlR₀ : Rl ≤ R₀ := (le_max_right _ _).trans hR₀
  -- Automorphy of the Eisenstein series at the imaginary parameters and of the test form.
  have hMero : EisensteinMeromorphicContinuationStatement.{0} := eisensteinMeromorphicContinuation
  have hEaut : ∀ x, IsAutomorphicFunctionOn F G hsmooth hcalc
      (AdelicGroupPoints.rationalSubgroup F G) Kinf rho (E (Lm x)) := fun x => by
    have h := eisensteinHolomorphyAutomorphy (fam.iU P) r hA hT hKP rho hsmooth hcalc hMero
      fam.connectedReductive (fam.isUnipotentRadical P) hMax hN hrho φ hφ.1 E DE hEmer hEreg _
      (hDE ⟨eI x, rfl⟩)
    change IsAutomorphicFunctionOn F G hsmooth hcalc (AdelicGroupPoints.rationalSubgroup F G) Kinf
      rho (E (ec (imaginarySlice x)))
    rw [hec x]
    exact h
  let u : (Fin n → ℝ) → QG → ℂ := fun x q =>
    E (Lm x) ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G)
  let v : QG → ℂ := fun q => Φ ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G)
  have hu : ∀ x, Measurable (u x) := fun x =>
    (eisInc_continuous_out (hEaut x).2.1.1 (hEaut x).1).measurable
  have hv : Measurable v := (eisInc_continuous_out hΦ.1.2.1.1 hΦ.1.1).measurable
  -- The working set: the generic region inside the open dense set of the proper shell bounds.
  let W : Set (Fin n → ℝ) := U ∩ Ug
  have hWU : W ⊆ U := inter_subset_left
  have hUopen : IsOpen U := hDU ▸ hDo.preimage continuous_imaginarySlice
  have hUcl : U ⊆ closure W := by
    intro x hx
    exact hUopen.inter_closure ⟨hx, by rw [hUgd.closure_eq]; exact mem_univ x⟩
  have hreg : ∀ x ∈ U, ∀ I, (e₀ x I).IsRegular := fun x hx I =>
    (e₀ x I).isRegular_of_mem_genericParameterRegion hx ((hexp x hx).2 I)
  have hEW : ∀ x, E (imaginaryParameter F (fam.P P) (eI x)) = E (Lm x) := fun x => by
    change _ = E (ec (imaginarySlice x))
    rw [hec x]
  have hshell := hbounds R₀ hRlR₀ hT₀ W inter_subset_right u v e₀ hu hv
    (fun x hx => by rw [hEW]; exact (hexp x (hWU hx)).1)
    (fun x hx I => hreg x (hWU hx) I)
    (fun J hJ hJne x hx I hI EI s φI hEI hdec y k => by
      rw [hEW] at hEI
      exact horth J hJ hJne x (hWU hx) I hI EI s φI hEI hdec y k)
    (fun δ hδ B₀ hB₀ hbd => hbot δ hδ B₀ (hB₀.trans hWU) hbd)
    (fun δ hδ B₀ hB₀ hbd J hJ hJne => by
      obtain ⟨Mb, εb, p, hMb, hεb, hb⟩ := hpt δ hδ B₀ (hB₀.trans hWU) hbd J hJ hJne
      refine ⟨Mb, εb, p, hMb, hεb, fun x hx t ht s hs hregt hst g hg => ?_⟩
      have hψx := hψ J hJ hJne x
      rw [hEW] at hψx
      obtain ⟨h1, h2, h3, h4⟩ := hb x hx (ψ J x) (ψΦ J) hψx (hψΦ J) t ht s hs hregt hst g hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ‖E (Lm x) _‖ ≤ _
        rw [eisInc_out_mk (hEaut x).1 g]
        exact h1
      · change ‖Φ _‖ ≤ _
        rw [eisInc_out_mk hΦ.1.1 g]
        exact h2
      · change ‖E (Lm x) _ - _‖ ≤ _
        rw [eisInc_out_mk (hEaut x).1 g]
        exact h3
      · change ‖Φ _ - _‖ ≤ _
        rw [eisInc_out_mk hΦ.1.1 g]
        exact h4)
  -- The integrand of the truncated pairing.
  have hint_eq : ∀ x, fam.truncatedPairingIntegrand 1 (E (Lm x)) Φ = fun q => u x q * star (v q) :=
    fun x => by
      funext q
      simp only [truncatedPairingIntegrand, eisInc_centralTranslate_one]
      rfl
  have hincW := hinc R₀ hRcR₀ eT vol (fun x q => u x q * star (v q)) e₀ W f imaginarySlice
    (fun x hx I => hreg x (hWU hx) I)
    (fun T' hT' x => by rw [← hint_eq x]; exact (hcontA T' hT').2 x)
    (fun T' hT' x hx => (hf T' hT').2 x (hWU hx)) hshell
  -- Pass from `W` to `U` by continuity.
  have hcont : ∀ t, fam.IsRegularTruncationParameter R₀ (eT.symm t) → ContinuousOn (Δt t) U := by
    intro t ht
    have hA' : Continuous (A (eT.symm t)) := (hcontA _ ht).1
    have hfc : ContinuousOn (fun x => f (eT.symm t) (imaginarySlice x)) U := by
      refine ((hf _ ht).1.continuousOn).comp continuous_imaginarySlice.continuousOn ?_
      intro x hx
      have : x ∈ imaginarySlice ⁻¹' D := hDU ▸ hx
      exact this
    exact hA'.continuousOn.sub hfc
  refine fam.denseComparableIncrements eT R₀ U W Δt hWU hUcl hcont ?_
  intro δ hδ B₀ hB₀ hbd
  obtain ⟨B, ε, hB, hε, hb⟩ := hincW δ hδ B₀ hB₀ hbd
  refine ⟨B, ε, hB, hε, fun x hx t ht s hs hregt hst => ?_⟩
  have h := hb x hx t ht s hs hregt hst
  simp only [Δt, A, truncatedPairing, hint_eq x]
  exact h

end Langlands.Global.StandardParabolicFamily
