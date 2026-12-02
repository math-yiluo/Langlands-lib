import Langlands.Global.AdelicWeakShellFactorDecomposition
import Langlands.Global.AdelicWeakShellAveragingAssembly
import Langlands.Global.AdelicWeakShellEisensteinSurjectiveSlice
import Langlands.Global.AdelicWeakShellTestSlice
import Langlands.Global.AdelicLowerInductionEstimate
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicStandardTopAutomorphy

/-! # The Levi-level model of a shell for an Eisenstein series and a test form

In the proof of Lemma 7.2 of P. Delorme, *On the spectral theorem of Langlands* (Advances in
Mathematics 426 (2023), journal pp. 26–29), the integral over the shell of a proper standard
parabolic `Q` of the weak constant terms of an Eisenstein series `E(λ)` and of a test form `Φ` is
compared with `J_Q(T, λ)`: the normalized restrictions of the weak constant terms to `M_Q` are
finite combinations of lower forms ("using K-finiteness", journal p. 29), Theorem 7.1 for `M_Q`
(the induction hypothesis) compares the lower truncated pairings with the regularized ones, and
Lemma 3.8 (iv) with integration over `K` identifies the averaged lower exponential polynomials
with the ambient ones.

This module combines the Library's statements of these steps, for `Q = P_J`, into the predicate
`HasWeakShellLeviModel` of `Langlands.Global.AdelicWeakShellLeviModel`:
`weakShellEisensteinSurjectiveSlice` (the slice of the weak constant term of the Eisenstein
series as a finite combination of continued Eisenstein series of `M_J`, at parameters given by
surjective linear maps), `weakShellTestSlice` (the slice of
the weak constant term of the test form, padded here by the zero form),
`lowerInductionComparisons` (Theorem 7.1 for `M_J` at the finitely many pairs),
`eisensteinHolomorphyAutomorphy` with `eisensteinMeromorphicContinuation` (automorphy of the
continued Eisenstein series of `G` and of `M_J` at imaginary parameters),
`weakShellAveragingOfSlices` (the averaging identity) and
`weakShellLeviModel_of_factorDecomposition`.

The statement `WeakShellLeviModelOfEisensteinStatement` (proved by
`weakShellLeviModelOfEisenstein`) is conditional. It assumes
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
and `EisensteinImaginaryContinuationStatement`, the truncation estimate for `M_J`, and, for the
parameters of a bounded set `B₀`, the weak pairing expansions of the ambient pairs, their
regularity, the orthogonality of the sliced remainders of their finite-twist decompositions and
the integrability of the product of the weak constant terms on the lifted shells. The set of good
parameters it produces is open and dense.
-/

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

private local instance eisModelAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance eisModelAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance eisModelFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance eisModelMonoSplit (Q : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily Q).i.hom.hom.left :=
  (fam.intrinsicStandardFamily Q).maximalSplit.isSplitSubtorus.mono
private local instance eisModelFintypeWeyl (Q : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily Q).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily Q).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily Q).maximalSplit)
private local instance eisModelMonoRoot (Q : StandardIndex F G fam.i fam.ν)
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

/-- Conditional construction of the Levi-level model of the shell of `P_J` for the Eisenstein
series `E` of a square-integrable inducing form `φ` of `P_P`, at the imaginary parameters
`i (eI x)`, and a logarithmically square-integrable automorphic form `Φ`. Under the three stated
hypotheses `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` and `EisensteinImaginaryContinuationStatement`,
closedness of `rho`, maximal compactness of `K` and of its preimages in the
standard Levi subgroups, nonemptiness of `J`, the truncation estimate for `M_J` at the cutoff
`fam.intrinsicLeviTruncationParameter J T₀` and the Haar scales `sc`, there are weak constant
terms `ψ x` of `E (i (eI x))` along `P_J`, an open dense set `Good` of parameters and a threshold
`Rl` such that for every `R₀ ≥ Rl`, `δ > 0` and bounded `B₀ ⊆ Good`, functions `u₀ x`, `v₀` on
`P_J(F)\G(𝔸)¹` descending from `ψ x` and `ψΦ`, together with ambient data `data x` that are
weak pairing expansions (at the central translate `1`), regular at the indices `I ≤ J`, whose
sliced remainders are orthogonal along the lower indices, and whose products are integrable on
the lifted shells, satisfy `HasWeakShellLeviModel`. -/
def WeakShellLeviModelOfEisensteinStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  EisensteinWeakBruhatConstantTermStatement →
  EisensteinImaginaryContinuationStatement →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ L : Idx, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  J.val.Nonempty →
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
    ∀ (R₀ δ : ℝ), Rl ≤ R₀ → 0 < δ →
    ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ → B₀ ⊆ Good →
    ∀ (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ)
      (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I),
      (∀ (x : Fin n → ℝ) (h : normOneSubgroup F G),
        u₀ x (LeftCosetSpace.mk Γ h) = ψ x h.val) →
      (∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk Γ h) = ψΦ h.val) →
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
      (∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        IntegrableOn (fun q => u₀ x q * star (v₀ q))
          (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY) →
      fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀

/-- The zero function is a logarithmically square-integrable automorphic form. -/
private theorem isLogSquareIntegrableAutomorphicForm_zero_levi :
    IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM 0 := by
  refine ⟨((low).isAutomorphicOn_top_iff rhoM hsM hcM KMinf 0).mp
    ((low).isAutomorphicOn_zero hsM KMinf rhoM (low).top), ⟨0, fun _ _ _ => by simp⟩, 0, ?_⟩
  simp

/-- Proof of `WeakShellLeviModelOfEisensteinStatement`: the Eisenstein side comes from
`weakShellEisensteinSurjectiveSlice`, the test side from `weakShellTestSlice` padded by the zero
form, the lower comparisons from `lowerInductionComparisons`; `Good` is the intersection of the
preimages of the open dense lower generic sets under the surjective, hence open, linear maps
`yL j` (dense by `dense_iInter_of_isOpen`), and `Rl` the sum of the absolute values of the lower
thresholds. Automorphy from `eisensteinHolomorphyAutomorphy` (with
`eisensteinMeromorphicContinuation`) and the averaging identity `weakShellAveragingOfSlices` feed
`weakShellLeviModel_of_factorDecomposition`. -/
theorem weakShellLeviModelOfEisenstein :
    fam.WeakShellLeviModelOfEisensteinStatement J hK C rho hsmooth hcalc := by
  classical
  intro hExp hWB hCont hN hrho hMax hMaxL hJ hKM CM hCM vol volM hvol hvolM T₀ hlowEst sc hsc
    P φ hφ hKP r _ _ _ hA hT E DE hDE hEmer hEreg n eI nL eL ecL hecL m nZ eT eZ Φ ψΦ hΦ hψΦ
  have hMero : EisensteinMeromorphicContinuationStatement.{0} := eisensteinMeromorphicContinuation
  have hrhoM : IsClosedSubgroup rhoM := fam.isClosedSubgroup_leviRestrict J rho hrho
  -- The Eisenstein side.
  obtain ⟨Iu, _, PL, φL, EL, DL, yL, α, ψ, hyLs, hφL, hDL, hELmer, hELreg, hψ, hαc, hαb, hslice,
    hshell⟩ := fam.weakShellEisensteinSurjectiveSlice J hK rho hsmooth hcalc hExp hWB hCont hrho
      hMax hMaxL hKM P φ hφ hKP r hA hT E DE hDE hEmer hEreg eI eL ecL hecL
  -- The test side, padded by a zero test.
  obtain ⟨t, β, Φl, hΦl, hβc, hβb, -, hβtest, hβshell⟩ :=
    fam.weakShellTestSlice J hK rho hsmooth hcalc hN hrho hMax (hMaxL J) hKM Φ ψΦ hΦ hψΦ
  let β' : Option (Fin t) → X → K → ℂ := fun o y k => Option.elim o 0 (fun l => β l y k)
  let Φl' : Option (Fin t) → FunM := fun o => Option.elim o 0 Φl
  have hΦl' : ∀ o, IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM (Φl' o) := by
    intro o
    cases o with
    | none => exact fam.isLogSquareIntegrableAutomorphicForm_zero_levi J rho (K := K)
    | some l => exact hΦl l
  have hβ'c : ∀ o, Continuous (fun p : X × K => β' o p.1 p.2) := by
    intro o
    cases o with
    | none => exact continuous_const
    | some l => exact hβc l
  -- The lower comparisons for the pairs.
  obtain ⟨R, expansion, generic, hgen, hexpgen, hcomp⟩ :=
    fam.lowerInductionComparisons J (K := K) hKM CM (cutoff T₀) volM hlowEst rhoM hsM hcM hrhoM
      PL φL Φl' hΦl' hφL (fun j => (low).isClosedImmersion_p (PL j))
      (fun j => (low).isIwasawaCompact_index hKM (PL j)) (fun j => root[low, PL j])
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun j => ((low).isCompatible (PL j)).splitComponent.1.isSplitSubtorus.1)
      (fun _ => (low).maximalSplit.isSplitSubtorus.1) EL DL hDL hELmer hELreg
      (fun j => eL (PL j)) (fun j => ecL (PL j)) eT eZ (fun j y => hecL (PL j) y)
  let Good : Set (Fin n → ℝ) := ⋂ p : Iu × Option (Fin t), (yL p.1) ⁻¹' generic p
  have hGoodOpen : IsOpen Good :=
    isOpen_iInter_of_finite fun p => (hgen p).1.preimage (yL p.1).continuous
  have hGoodDense : Dense Good :=
    dense_iInter_of_isOpen (fun p => (hgen p).1.preimage (yL p.1).continuous)
      (fun p => (hgen p).2.preimage
        ((yL p.1 : (Fin n → ℝ) →ₗ[ℝ] (Fin (nL (PL p.1)) → ℝ)).isOpenMap_of_finiteDimensional
          (hyLs p.1)))
  refine ⟨ψ, Good, ∑ p : Iu × Option (Fin t), |R p|, hGoodOpen, hGoodDense, hψ, ?_⟩
  intro R₀ δ hR₀ hδ B₀ hB₀ hGood u₀ v₀ data hu₀ hv₀ hdataexp hdatareg horth hlift
  have hmem : ∀ x ∈ B₀, ∀ p : Iu × Option (Fin t), yL p.1 x ∈ generic p :=
    fun x hx p => Set.mem_iInter.mp (hGood hx) p
  have hRp : ∀ p, R p ≤ R₀ := fun p =>
    (le_abs_self (R p)).trans ((Finset.single_le_sum (fun q _ => abs_nonneg (R q))
      (Finset.mem_univ p)).trans hR₀)
  let φx : (Fin n → ℝ) → Iu → FunM := fun x j =>
    EL j (ecL (PL j) (fun i => (yL j x i : ℂ) * Complex.I))
  let Ei : (Fin n → ℝ) → Iu × Option (Fin t) → ∀ L : IdxL, (low).UnitaryPairingExpansion L :=
    fun x p => expansion p (yL p.1 x) 1
  -- Automorphy of the continued Eisenstein series of `G` and of `M`.
  have hEaut : ∀ x, IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf rho
      (E (imaginaryParameter F (fam.P P) (eI x))) := fun x =>
    eisensteinHolomorphyAutomorphy (fam.iU P) r hA hT hKP rho hsmooth hcalc hMero
      fam.connectedReductive (fam.isUnipotentRadical P) hMax hN hrho φ hφ.1 E DE hEmer hEreg _
      (hDE ⟨eI x, rfl⟩)
  have hELaut : ∀ x j, (low).IsAutomorphicOn hsM KMinf rhoM (low).top (φx x j) := by
    intro x j
    have hmemD : ecL (PL j) (fun i => (yL j x i : ℂ) * Complex.I) ∈ DL j := by
      rw [hecL]
      exact hDL j ⟨_, rfl⟩
    exact ((low).isAutomorphicOn_top_iff rhoM hsM hcM KMinf _).mpr
      (eisensteinHolomorphyAutomorphy ((low).iU (PL j)) (root[low, PL j])
        ((low).isCompatible (PL j)).splitComponent.1.isSplitSubtorus.1
        (low).maximalSplit.isSplitSubtorus.1 ((low).isIwasawaCompact_index hKM (PL j)) rhoM hsM
        hcM hMero (low).connectedReductive ((low).isUnipotentRadical (PL j)) (hMaxL J) hN hrhoM
        (φL j) (hφL j).1 (EL j) (DL j) (hELmer j) (hELreg j) _ hmemD)
  -- The averaging identity at every parameter of `B₀`.
  have havg : ∀ x ∈ B₀, ∀ (I : Idx) (hI : I ≤ J) (y : X)
      (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      ∑ p : Iu × Option (Fin t), (∫ k, α x p.1 y k * starRingEnd ℂ (β' p.2 y k)
          ∂compactHaarProbability F G K hK.isCompact) * (Ei x p (Lₗ(I, hI))).eval c' =
        ((sc I : ℝ) : ℂ) * (data x I).eval (fam.nestedRelativeSplitAdd hI (y, c')) := by
    intro x hx I hI y c'
    have hψfac : ∀ (y₁ : X) (k : K),
        fam.normalizedRelativeLeviSlice y₁ k (ψ x) = ∑ j, α x j y₁ k • φx x j := by
      intro y₁ k
      funext m'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hslice x y₁ k m'
    have htest : ∀ (I' : Idx) (hI' : I' ≤ J) (χ : Fun),
        fam.IsWeakConstantTerm hsmooth Kinf rho I' Φ χ →
        ∃ weak : Option (Fin t) → FunM,
          (∀ o, (low).IsWeakConstantTerm hsM KMinf rhoM (Lₗ(I', hI')) (Φl' o) (weak o)) ∧
          ∀ (y₁ : X) (k : K) (m' : normOneSubgroup F M),
            fam.normalizedRelativeLeviSlice y₁ k χ m'.val = ∑ o, β' o y₁ k * weak o m'.val := by
      intro I' hI' χ hχ
      obtain ⟨weak, hweak, hid⟩ := hβtest I' hI' χ hχ
      refine ⟨fun o => Option.elim o 0 weak, fun o => ?_, fun y₁ k m' => ?_⟩
      · cases o with
        | none =>
          have h0 := (low).isWeakConstantTerm_sum_smul (Lₗ(I', hI')) hsM KMinf rhoM
            (f := fun i : Fin 0 => i.elim0) (g := fun i : Fin 0 => i.elim0)
            (fun i => i.elim0) (fun i => i.elim0) (fun _ => 0)
          simpa [Φl', Option.elim] using h0
        | some l => exact hweak l
      · rw [Fintype.sum_option, hid y₁ k m']
        simp [β']
    exact fam.weakShellAveragingOfSlices J hK rho hsmooth hcalc hKM hMax hrho (hMaxL J) sc hsc
      (E (imaginaryParameter F (fam.P P) (eI x))) Φ (ψ x) (data x) (hEaut x).2.1.1 (hEaut x).1
      (hdataexp x hx) (hψ x) (α x) β' (φx x) Φl' (Ei x) (hαc x) hβ'c (hELaut x) hψfac htest
      (fun p => (hexpgen p (yL p.1 x) (hmem x hx p) 1).1) (horth x hx) I hI y c'
  obtain ⟨Cα, hCα, hαB⟩ := hαb B₀ hB₀
  obtain ⟨Cβ, s, hCβ, hβB⟩ := hβb
  refine fam.weakShellLeviModel_of_factorDecomposition J hK C hKM (hMaxL J) CM hCM hJ hvol hvolM
    sc hsc eT T₀ R₀ δ hδ u₀ v₀ data B₀ α β' φx Φl' Ei (fun x => (hshell x (u₀ x) (hu₀ x)).1)
    (hβshell v₀ hv₀).1 hdatareg (fun x hx p L => (hexpgen p (yL p.1 x) (hmem x hx p) 1).2 L)
    (fun x _ => (hshell x (u₀ x) (hu₀ x)).2) ?_ (fun x _ j => (hαc x j).measurable)
    (fun o => (hβ'c o).measurable) ⟨Cα, 0, hCα, fun x hx j y k => by simpa using hαB x hx j y k⟩
    ⟨Cβ, s, hCβ, fun o y k => ?_⟩ havg hlift ?_
  · intro y k q
    rw [(hβshell v₀ hv₀).2 y k q, Fintype.sum_option]
    simp [β', Φl']
  · cases o with
    | none => simpa [β'] using mul_nonneg hCβ (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖) s)
    | some l => exact hβB l y k
  · intro δM hδM
    exact hcomp (fun j => yL j) R₀ B₀ hB₀ hRp (fun x hx p => hmem x hx p) δM hδM

end Langlands.Global.StandardParabolicFamily
