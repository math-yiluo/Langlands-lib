import Langlands.Global.AdelicWeakShellEisensteinModel
import Langlands.Global.AdelicWeakShellLeviModel
import Langlands.Global.AdelicCharacteristicShellErrorIntegral
import Langlands.Automorphic.GroupSchemeRestrictionContinuousL2

/-! # Weak shell remainder data for an Eisenstein series and a test form

In the proof of Lemma 7.2 of P. Delorme, *On the spectral theorem of Langlands* (Advances in
Mathematics 426 (2023), journal pp. 26–30), the integral `I_Q(T, λ)` of `E(λ) conj Φ` over the
shell of a proper standard parabolic `Q` is first compared with the integral `I^w_Q(T, λ)` of the
product of the weak constant terms `E(λ)^w_Q conj Φ^w_Q` ((7.22), journal p. 28, from the
pointwise bounds (7.17), (7.18) of journal p. 27, the tempered estimate for `Φ` and the uniform
estimate for Eisenstein series). Then `I^w_Q(T, λ)` is compared with `J_Q(T, λ)`, which uses the
induction hypothesis for `M_Q` (journal pp. 28–29).

The predicate `HasWeakShellRemainderData` of `Langlands.Global.AdelicProperShellRemainderBounds`
records, for one shell, the pointwise bounds and the comparison of the weak shell integral with
the weighted relative face integrals. This module proves it for `Q = P_J`, the Eisenstein series
`E(φ, λ)` of a square-integrable inducing form at imaginary parameters and a test form `Φ`, from
pointwise bounds stated directly with the weak constant terms on `G(𝔸)`:

* `weakShellLeviModelOfEisenstein` (module `Langlands.Global.AdelicWeakShellEisensteinModel`)
  gives the weak constant terms `ψ x`, the open dense set `Good` of parameters and the Levi-level
  model `HasWeakShellLeviModel` for functions on `P_J(F) \ G(𝔸)¹` that descend from the weak
  constant terms;
* the functions `u₀ x`, `v₀` on `P_J(F) \ G(𝔸)¹` are constructed here from `ψ x` and from the
  weak constant term of `Φ`, which are left invariant under `P_J(F)` and continuous;
* `characteristicShellErrorIntegral_of_onPoints` (module
  `Langlands.Global.AdelicCharacteristicShellErrorIntegral`) turns the pointwise bounds into the
  integrability of `u₀ x · conj v₀` on the lifted shells, which is a hypothesis of
  `weakShellLeviModelOfEisenstein`;
* `weakShellRemainderData_of_leviModel` (module `Langlands.Global.AdelicWeakShellLeviModel`)
  concludes.

The statement `WeakShellRemainderDataOfEisensteinStatement` (proved by
`weakShellRemainderDataOfEisenstein`) is conditional. It assumes
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
and `EisensteinImaginaryContinuationStatement`, the truncation estimate for `M_J`, and, for the
parameters of a bounded set `B₀`, the weak pairing expansions of the ambient pairs, their
regularity, the orthogonality of the sliced remainders of their finite-twist decompositions and
the pointwise bounds of type (7.17), (7.18). It does not prove these bounds. -/


noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

private local instance eisRemAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance eisRemAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance eisRemFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance eisRemMonoSplit (Q : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily Q).i.hom.hom.left :=
  (fam.intrinsicStandardFamily Q).maximalSplit.isSplitSubtorus.mono
private local instance eisRemFintypeWeyl (Q : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily Q).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily Q).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily Q).maximalSplit)
private local instance eisRemMonoRoot (Q : StandardIndex F G fam.i fam.ν)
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
local notation "M" => fam.M J
local notation "FunM" => (AdelicGroupPoints F (fam.M J) → ℂ)
local notation "T" => fam.T
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
  (fam.intrinsicStandardFamily J).ν
set_option quotPrecheck false in
local notation "ParamL[" L "]" => ComplexCharacterParameter F ((fam.intrinsicStandardFamily J).P L)
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace Γ
local notation "dY" => LeftCosetSpace.haarQuotientMeasure Γ
  (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
local notation "cutoff" => fam.intrinsicLeviTruncationParameter J
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "KMinf" => (K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom).comap
  (ofInfinite F M).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)
set_option quotPrecheck false in
local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

local notation "QG" => NormOneRationalQuotient F G
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

/-- **Weak shell remainder data for an Eisenstein series and a test form** (Delorme 2023, proof
of Lemma 7.2, journal pp. 27–29). The hypotheses before the conclusion are those of
`WeakShellLeviModelOfEisensteinStatement` together with `IsRationalCovering C`: the statements
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`,
`EisensteinImaginaryContinuationStatement`; a closed matrix embedding `rho` with `0 < N`; `K`
maximal compact, with maximal compact inverse images in the standard Levi factors; `J` nonempty;
Iwasawa coverage `hKM` and rationally covering compact factors `CM` for `M_J`; Haar weights `vol`,
`volM`; the truncation estimate for `M_J` at the lower cutoff `cutoff T₀`; the Haar scalars `sc`;
a square-integrable inducing form `φ` of `P_P` with a root presentation `r` and a continued
family `E` on a domain `DE` containing the imaginary parameters, equal to the Eisenstein series
of `φ` on a regular region; real and complex coordinates `eI`, `eL`, `ecL`, `eT`; and a
logarithmically square-integrable automorphic form `Φ` with a weak constant term `ψΦ` along
`P_J`.

The conclusion provides weak constant terms `ψ x` of `E (i eI x)` along `P_J`, a set `Good` of
parameters that is open and dense, and a threshold `Rl` such that, for every `R₀ ≥ Rl` with
`α(T₀) ≤ R₀` for all simple relative roots `α`, every `δ > 0`, every bounded `B₀ ⊆ Good`, all
functions `u x`, `v` on `G(F) \ G(𝔸)¹` and all data `data x I`: if for `x ∈ B₀` the data are weak
pairing expansions of `(E (i eI x), Φ)` and regular for `I ≤ J`, the sliced remainders of the
finite-twist decompositions of the weak constant terms of `E (i eI x)` along `P_I`, `I ≤ J`, are
orthogonal along the lower indices, and there are `Mb, εb > 0` and `p` such that at every point
`g` of the shell of `J`, with `w = ‖δ_{P_0}^{1/2}(g)‖`,
`‖u x [g]‖, ‖v [g]‖ ≤ w Mb (1 + ‖t‖)^p` and
`‖u x [g] - ψ x g‖, ‖v [g] - ψΦ g‖ ≤ w Mb e^{-εb ‖t‖}`,
then `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀`. -/
def WeakShellRemainderDataOfEisensteinStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  EisensteinWeakBruhatConstantTermStatement →
  EisensteinImaginaryContinuationStatement →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ L : Idx, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  J.val.Nonempty →
  IsRationalCovering C →
  ∀ (hKM : IsIwasawaCompact ((low).p (low).bot) KM)
    (CM : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
      (Standard.leviScheme (low).i (low).ν ∅)), IsRationalCovering CM →
  ∀ {vol : Idx → ℝ} {volM : IdxL → ℝ}, fam.IsTruncationHaarWeight hK vol →
    (low).IsTruncationHaarWeight hKM volM →
  ∀ T₀ : V T, (low).TruncationEstimateAtStatement hKM CM (cutoff T₀) volM →
  ∀ (sc : Idx → ℝ≥0), (∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
        ((sc I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I))))) →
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
  ∀ {n : ℕ} (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)) {nL : IdxL → ℕ}
    (eL : ∀ L : IdxL, (Fin (nL L) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((low).P L))
    (ecL : ∀ L : IdxL, (Fin (nL L) → ℂ) ≃ₗ[ℂ] ParamL[L]),
    (∀ (L : IdxL) (z : Fin (nL L) → ℝ),
      ecL L (fun i => (z i : ℂ) * Complex.I) = imaginaryParameter F ((low).P L) (eL L z)) →
  ∀ {m nZ : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ))
    (_ : RealCharacterDual F ((low).P (low).top) ≃ₗ[ℝ] (Fin nZ → ℝ))
    (Φ ψΦ : Fun), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψΦ →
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
        fam.IsWeakConstantTerm hsmooth Kinf rho I (E (imaginaryParameter F (fam.P P) (eI x))) EI →
        fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc
          (fam.isIwasawaCompact_index hK I) EI s φI →
        ∀ (y : X) (k : K),
          (low).IsSquareIntegrableOrthogonal KM
            ((low).isIwasawaCompact_index hKM (Lₗ(I, hI))).isCompact rhoM hsM hcM (Lₗ(I, hI))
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
              ‖v (LeftCosetSpace.mk ΓG g) - ψΦ g.val‖ ≤
                ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) →
      fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀

/-- A function automorphic on the parabolic quotient of `P_J` is invariant under the rational
norm-one points of `P_J`. -/
private theorem eisRem_invariant {f : Fun} (hf : fam.IsAutomorphicOn hsmooth Kinf rho J f)
    (g0 : Γ) (h : normOneSubgroup F G) : f ((g0 : normOneSubgroup F G) * h).val = f h.val := by
  obtain ⟨_, _, ⟨y, rfl⟩, rfl⟩ := g0
  have hmem : map F (fam.P J) G (fam.p J) (rational F (fam.P J) y) ∈ rationalImage F (fam.p J) :=
    ⟨y, rfl⟩
  exact hf.1 _ (rationalImage_le_parabolicQuotientSubgroup _ _ _ (fam.isCompatible J).levi
    (fam.isUnipotentRadical J) hmem) h.val

/-- `weakShellLeviModelOfEisenstein` gives `ψ`, `Good`, `Rl`. The functions `u₀ x`, `v₀` on
`P_J(F) \ G(𝔸)¹` are the descents of `ψ x` and `ψΦ`, which are automorphic on the parabolic
quotient (`IsWeakConstantTerm.isAutomorphicOn`), hence left `P_J(F)`-invariant and continuous.
The pointwise bounds give `‖ψ x g‖, ‖ψΦ g‖ ≤ w (Mb (1 + ‖t‖)^p + Mb)` on the shell points, so
`characteristicShellErrorIntegral_of_onPoints` shows that `u₀ x · conj v₀` is integrable on the
lifted shells. The model statement then gives `HasWeakShellLeviModel`, and
`weakShellRemainderData_of_leviModel` concludes. -/
theorem weakShellRemainderDataOfEisenstein :
    fam.WeakShellRemainderDataOfEisensteinStatement J hK C rho hsmooth hcalc := by
  classical
  intro hExp hWB hCont hN hrho hMax hMaxL hJ hcov hKM CM hCM vol volM hvol hvolM T₀ hlowEst sc hsc
    P φ hφ hKP r _ _ _ hA hT E DE hDE hEmer hEreg n eI nL eL ecL hecL m nZ eT eZ Φ ψΦ hΦ hψΦ
  obtain ⟨ψ, Good, Rl, hopen, hdense, hψ, hmodel⟩ :=
    fam.weakShellLeviModelOfEisenstein J hK C rho hsmooth hcalc hExp hWB hCont hN hrho hMax hMaxL
      hJ hKM CM hCM hvol hvolM T₀ hlowEst sc hsc P φ hφ hKP r hA hT E DE hDE hEmer hEreg eI eL ecL
      hecL eT eZ Φ ψΦ hΦ hψΦ
  refine ⟨ψ, Good, Rl, hopen, hdense, hψ, ?_⟩
  intro R₀ δ hR₀ hT₀ hδ B₀ hB₀ hGood u v data hdataexp hdatareg horth hpt
  have hautψ : ∀ x, fam.IsAutomorphicOn hsmooth Kinf rho J (ψ x) := fun x => (hψ x).isAutomorphicOn
  have hautΦ : fam.IsAutomorphicOn hsmooth Kinf rho J ψΦ := hψΦ.isAutomorphicOn
  let u₀ : (Fin n → ℝ) → Y → ℂ := fun x =>
    LeftCosetSpace.lift Γ (fun h : normOneSubgroup F G => ψ x h.val)
      (fam.eisRem_invariant J rho hsmooth (hautψ x))
  let v₀ : Y → ℂ :=
    LeftCosetSpace.lift Γ (fun h : normOneSubgroup F G => ψΦ h.val)
      (fam.eisRem_invariant J rho hsmooth hautΦ)
  have hu₀mk : ∀ x (h : normOneSubgroup F G), u₀ x (LeftCosetSpace.mk Γ h) = ψ x h.val :=
    fun _ _ => rfl
  have hv₀mk : ∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk Γ h) = ψΦ h.val := fun _ => rfl
  have hu₀c : ∀ x, Continuous (u₀ x) := fun x =>
    LeftCosetSpace.continuous_lift _ _ _ ((hautψ x).2.1.1.comp continuous_subtype_val)
  have hv₀c : Continuous v₀ :=
    LeftCosetSpace.continuous_lift _ _ _ (hautΦ.2.1.1.comp continuous_subtype_val)
  obtain ⟨Mb, εb, p, hMb, hεb, hbd⟩ := hpt
  have hlift : ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      IntegrableOn (fun q => u₀ x q * star (v₀ q))
        (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY := by
    obtain ⟨T₁, A, hA, hint⟩ := fam.characteristicShellErrorIntegral_of_onPoints J hK C eT hcov T₀
    intro x hx t ht s hs hreg hst
    refine (hint (eT.symm t) (eT.symm s) (fun q => u₀ x q * star (v₀ q))
      ((hu₀c x).mul hv₀c.star).measurable ((Mb * (1 + ‖t‖) ^ p + Mb) ^ 2) (by positivity)
      fun g hg => ?_).1
    obtain ⟨h1, h2, h3, h4⟩ := hbd x hx t ht s hs hreg hst g hg
    set w := ‖fam.minimalShellHalfModulus hK g.val‖
    have hw : 0 ≤ w := norm_nonneg _
    have hexp : Real.exp (-(εb * ‖t‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hεb.le (norm_nonneg t)))
    have hMe : Mb * Real.exp (-(εb * ‖t‖)) ≤ Mb := mul_le_of_le_one_right hMb.le hexp
    have hu : ‖ψ x g.val‖ ≤ w * (Mb * (1 + ‖t‖) ^ p + Mb) := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψ x g.val) (u x (LeftCosetSpace.mk ΓG g)) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at this
      nlinarith
    have hv : ‖ψΦ g.val‖ ≤ w * (Mb * (1 + ‖t‖) ^ p + Mb) := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψΦ g.val) (v (LeftCosetSpace.mk ΓG g)) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at this
      nlinarith
    change ‖u₀ x (LeftCosetSpace.mk Γ g) * star (v₀ (LeftCosetSpace.mk Γ g))‖ ≤ _
    rw [hu₀mk, hv₀mk, norm_mul, norm_star]
    calc ‖ψ x g.val‖ * ‖ψΦ g.val‖
        ≤ (w * (Mb * (1 + ‖t‖) ^ p + Mb)) * (w * (Mb * (1 + ‖t‖) ^ p + Mb)) :=
          mul_le_mul hu hv (norm_nonneg _) (by positivity)
      _ = w ^ 2 * (Mb * (1 + ‖t‖) ^ p + Mb) ^ 2 := by ring
  have hmod := hmodel R₀ δ hR₀ hδ B₀ hB₀ hGood u₀ v₀ data hu₀mk hv₀mk hdataexp hdatareg horth hlift
  refine fam.weakShellRemainderData_of_leviModel J hK C hcov (hMaxL J) hvol T₀ R₀ hT₀ eT u v data δ
    hδ.le B₀ u₀ v₀ (fun x => (hu₀c x).measurable) hv₀c.measurable
    ⟨Mb, εb, p, hMb, hεb, fun x hx t ht s hs hreg hst g hg => ?_⟩ hmod
  obtain ⟨h1, h2, h3, h4⟩ := hbd x hx t ht s hs hreg hst g hg
  exact ⟨h1, h2, by rw [hu₀mk]; exact h3, by rw [hv₀mk]; exact h4⟩

end Langlands.Global.StandardParabolicFamily
