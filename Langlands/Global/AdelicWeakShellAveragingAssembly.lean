import Langlands.Global.AdelicWeakShellAveraging
import Langlands.Global.AdelicWeakShellSquareIntegrableSlice
import Langlands.Global.AdelicWeakConstantTermDirectness
import Langlands.Global.AdelicParameterTwistAutomorphyReduction

/-! # Assembling the averaging identity from the Levi slices of the weak constant terms

Let `J` be a standard index, `M = M_J`, `low` the intrinsic standard family of `M`, and for
`I ≤ J` let `L_I` be the intrinsic index of `P_I ∩ M` in `low`. The averaging identity
`WeakShellAveragingStatement` (module `Langlands.Global.AdelicWeakShellAveraging`) evaluates the
`K`-average of lower pairing expansions as a Haar scale times the ambient expansion at the nested
coordinates, once the normalized Levi slices of the two arguments are given as finite
combinations of functions on `M(𝔸)` with known lower pairing expansions. This module supplies
those inputs from the weak constant term data of a continuous automorphic function `f` and a test
function `Φ`:

* the ambient data satisfy `IsWeakConstantTermPairingExpansion` for `f` and `Φ` (weak constant
  terms along every `P_I`, finite-twist decompositions of the weak terms of `f`, and the
  expansions `data I` of the pairings of the retained twists with the weak terms of `Φ`);
* the normalized Levi slice of the weak constant term `ψ` of `f` along `P_J` is a finite
  combination `∑_j α_j(y, k) • EL_j` of automorphic functions on `M(F)\M(𝔸)`, on all of `M(𝔸)`;
* for every weak constant term `χ` of `Φ` along `P_I`, the slice of `χ` is, on the norm-one points
  of `M(𝔸)`, a combination `∑_l β_l(y, k) • w_l` of weak constant terms along `L_I` of fixed
  functions `Φl_l`;
* every pair `(EL_j, Φl_l)` has a lower `IsWeakConstantTermPairingExpansion` `Ei (j, l)`;
* the slice of the remainder of every finite-twist decomposition of a weak constant term of `f`
  along `P_I` satisfies the Library's orthogonality condition `IsSquareIntegrableOrthogonal`
  along `L_I`.

Under these hypotheses `weakShellAveragingOfSlices` proves the conclusion of
`WeakShellAveragingStatement` for the pairs: the sum over `(j, l)` of
`∫_K α_j(y, k) conj β_l(y, k) dk` times `(Ei (j, l) L_I).eval c'` is the Haar scale `sc I` times
`(data I).eval` at the nested coordinates. The retained square-integrable part along `P_I` is
related to the retained parts along `L_I` by `WeakShellSquareIntegrableSliceStatement` (module
`Langlands.Global.AdelicWeakShellSquareIntegrableSlice`), and the lower witnesses of different
pairs are aligned by the uniqueness of weak constant terms and of retained twist sums.

This is the evaluation behind the step "Using Lemma 3.8 (iv), the definition (7.9), for `M_Q`
and `R_1`, and integrating over `K`" in the proof of Lemma 7.2 (P. Delorme, *On the spectral
theorem of Langlands*, Adv. Math. 426 (2023), journal p. 29), at the level of the exponential
polynomials describing the pairings, with `Q = P_J`, `R_1 = L_I` and `P_1 = P_I`. The
orthogonality of the sliced remainders, the finite slice decompositions and the lower expansions
are hypotheses; the module does not prove them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

private local instance avgAssemblyAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance avgAssemblyAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance avgAssemblyFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "M" => fam.M J
local notation "FunM" => (AdelicGroupPoints F (fam.M J) → ℂ)
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
  (fam.intrinsicStandardFamily J).ν
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
local notation "dk" => compactHaarProbability F G K hK.isCompact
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

/-- The central translate by the unit is the identity. -/
private theorem avgAssembly_centralTranslate_one {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓕 : StandardParabolicFamily F G) (f : AdelicGroupPoints F G → ℂ) :
    𝓕.centralTranslate (1 : 𝓕.positiveSplitComponent 𝓕.top) f = f := by
  funext g
  change f (g * map F (𝓕.P 𝓕.top) G (𝓕.p 𝓕.top) 1) = f g
  rw [map_one, mul_one]

/-- **The averaging identity from the Levi slices of the weak constant terms.** Let `K` be a
maximal compact subgroup of `G(𝔸)` with Iwasawa coverage `hK` for the minimal standard parabolic,
`rho` a closed matrix embedding and `KM`, the inverse image of `K` in `M(𝔸)`, maximal compact with
Iwasawa coverage `hKM` for the minimal parabolic of `low`. For every `I ≤ J` let `sc I` be the
scale by which the Levi identification `normOnePointsIso (intrinsicNestedLeviIso J I hI)` carries
Haar measure to Haar measure. Let `f` be continuous and left invariant under `G(F)`, with weak
constant term `ψ` along `P_J`, and let `data` describe the pairings of `f` against `Φ` in the
sense of `IsWeakConstantTermPairingExpansion` (at the trivial central translate). Let `α`, `β` be
continuous coefficient functions on `X × K`, `EL j` automorphic functions on `M(F)\M(𝔸)` with
`slice_{y,k} ψ = ∑_j α j y k • EL j`, and `Φl l` functions on `M(𝔸)` such that the slice of every
weak constant term of `Φ` along `P_I` is, on norm-one points, `∑_l β l y k * w_l` for weak
constant terms `w_l` of `Φl l` along `L_I`. Let `Ei (j, l)` describe the lower pairings of `EL j`
against `Φl l`, and assume (with `Iv` nonempty) that the slice of the remainder of every
finite-twist decomposition of a weak constant term of `f` along `P_I` satisfies
`IsSquareIntegrableOrthogonal` along `L_I`. Then for every `I ≤ J`, `y` and coordinate vector
`c'` of `L_I`,
`∑_{(j, l)} (∫_K α j y k * conj (β l y k) dk) * (Ei (j, l) L_I).eval c'`
equals `sc I * (data I).eval (nestedRelativeSplitAdd hI (y, c'))`. -/
def WeakShellAveragingOfSlicesStatement (hKM : IsIwasawaCompact ((low).p (low).bot) KM) : Prop :=
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → IsMaximalCompactSubgroup F M KM →
  ∀ (sc : Idx → ℝ≥0), (∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
        ((sc I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I))))) →
  ∀ (f Φ ψ : Fun) (data : ∀ I : Idx, fam.UnitaryPairingExpansion I),
    Continuous f → IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) f →
    fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 f Φ data →
    fam.IsWeakConstantTerm hsmooth Kinf rho J f ψ →
  ∀ {Iu Iv : Type} [Fintype Iu] [Fintype Iv] [Nonempty Iv]
    (α : Iu → X → K → ℂ) (β : Iv → X → K → ℂ) (EL : Iu → FunM) (Φl : Iv → FunM)
    (Ei : Iu × Iv → ∀ L : IdxL, (low).UnitaryPairingExpansion L),
    (∀ j, Continuous (fun p : X × K => α j p.1 p.2)) →
    (∀ l, Continuous (fun p : X × K => β l p.1 p.2)) →
    (∀ j, (low).IsAutomorphicOn hsM KMinf rhoM (low).top (EL j)) →
    (∀ (y : X) (k : K), fam.normalizedRelativeLeviSlice y k ψ = ∑ j, α j y k • EL j) →
    (∀ (I : Idx) (hI : I ≤ J) (χ : Fun), fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ →
      ∃ weak : Iv → FunM,
        (∀ l, (low).IsWeakConstantTerm hsM KMinf rhoM (Lₗ(I, hI)) (Φl l) (weak l)) ∧
        ∀ (y : X) (k : K) (m : normOneSubgroup F M),
          fam.normalizedRelativeLeviSlice y k χ m.val = ∑ l, β l y k * weak l m.val) →
    (∀ p : Iu × Iv,
      (low).IsWeakConstantTermPairingExpansion hsM hcM rhoM hKM 1 (EL p.1) (Φl p.2) (Ei p)) →
    (∀ (I : Idx) (hI : I ≤ J) (EI : Fun) (s : Finset (ComplexCharacterParameter F (fam.P I)))
      (φ : ComplexCharacterParameter F (fam.P I) → Fun),
      fam.IsWeakConstantTerm hsmooth Kinf rho I f EI →
      fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc (fam.isIwasawaCompact_index hK I)
        EI s φ →
      ∀ (y : X) (k : K),
        (low).IsSquareIntegrableOrthogonal KM
          ((low).isIwasawaCompact_index hKM (Lₗ(I, hI))).isCompact rhoM hsM hcM (Lₗ(I, hI))
          (fam.normalizedRelativeLeviSlice y k
            (EI - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φ lam) lam))) →
  ∀ (I : Idx) (hI : I ≤ J) (y : X) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
    ∑ p : Iu × Iv, (∫ k, α p.1 y k * starRingEnd ℂ (β p.2 y k) ∂dk) * (Ei p (Lₗ(I, hI))).eval c' =
      ((sc I : ℝ) : ℂ) * (data I).eval (fam.nestedRelativeSplitAdd hI (y, c'))

/-- At the index `I`, the ambient data give the weak terms `E_I`, `Φ_I`, a finite-twist
decomposition of `E_I` and the expansion `data I`; the test hypothesis gives the weak terms `w_l`
and the slice identity for `Φ_I`; the lower witnesses give, for each pair, weak terms and
decompositions along `L_I`. Fixing `l₀ ∈ Iv`, the weak terms of `EL j` of the pairs `(j, l)` all
equal the one of `(j, l₀)` and the weak terms of `Φl l` equal `w_l` (`IsWeakConstantTerm.unique`),
so every retained twist sum of a pair `(j, l)` is the retained sum `B j` of `(j, l₀)`
(`IsSquareIntegrableTwistDecomposition.twistSum_eq`) and the lower expansions describe the
pairings of `B j` against `w_l`. The square-integrable slice identity
(`weakShellSquareIntegrableSlice`) writes the slice of the ambient retained sum as
`∑_j α j y k * B j`; both arguments are left invariant under `M_I(F)`; and the averaging identity
`weakShellAveraging` gives the conclusion. -/
theorem weakShellAveragingOfSlices (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.WeakShellAveragingOfSlicesStatement J hK rho hsmooth hcalc hKM := by
  classical
  intro hMax hrho hMaxM sc hsc f Φ ψ data hf hInv hdata hψ Iu Iv _ _ _ α β EL Φl Ei hαc hβc haut
    hψfac htest hwit horth I hI y c'
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  -- The ambient data at `I`: weak terms, the finite-twist decomposition and the expansion.
  obtain ⟨EQ, ΦQ, s, φ, hEQ, hΦQ, hdec, hexp⟩ := hdata I
  simp only [avgAssembly_centralTranslate_one] at hexp
  -- The test side at `I`.
  obtain ⟨weak, hweak, hgslice⟩ := htest I hI ΦQ hΦQ
  -- The lower witnesses at the intrinsic index of `I`, one for each pair.
  choose EQ' ΦQ' t φ' hEQ' hΦQ' hdec' hexp' using fun p => hwit p (Lₗ(I, hI))
  simp only [avgAssembly_centralTranslate_one] at hexp'
  obtain ⟨l₀⟩ : Nonempty Iv := inferInstance
  let B : Iu → FunM := fun j =>
    ∑ μ' ∈ t (j, l₀), ((low).isIwasawaCompact_index hKM (Lₗ(I, hI))).parameterTwist
      (φ' (j, l₀) μ') μ'
  -- Alignment of the pair witnesses.
  have hEQeq : ∀ p : Iu × Iv, EQ' p = EQ' (p.1, l₀) := fun p => (hEQ' p).unique (hEQ' (p.1, l₀))
  have hΦeq : ∀ p : Iu × Iv, ΦQ' p = weak p.2 := fun p => (hΦQ' p).unique (hweak p.2)
  have hsum : ∀ p : Iu × Iv,
      ∑ μ' ∈ t p, ((low).isIwasawaCompact_index hKM (Lₗ(I, hI))).parameterTwist (φ' p μ') μ' =
        B p.1 := by
    intro p
    have hr := (hdec' (p.1, l₀)).2
    rw [← hEQeq p] at hr
    exact IsSquareIntegrableTwistDecomposition.twistSum_eq (low) rhoM hsM hcM
      ((low).isIwasawaCompact_index hKM (Lₗ(I, hI))) (hdec' p) (t (p.1, l₀)) id (φ' (p.1, l₀))
      (hdec' (p.1, l₀)).1 hr
  have hEi : ∀ (p : Iu × Iv) (c'' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      Integrable ((low).squareIntegrablePairingIntegrand KM (Lₗ(I, hI))
          ((low).relativeParabolicSplitPoint (Lₗ(I, hI))
            (((low).relativeSplitCoordinatesEquiv (Lₗ(I, hI))).symm c'')) (B p.1) (weak p.2))
          ((low).squareIntegrablePairingMeasure KM hKM.isCompact (Lₗ(I, hI))) ∧
        (low).normalizedPairing KM hKM.isCompact (Lₗ(I, hI))
          ((low).relativeParabolicSplitPoint (Lₗ(I, hI))
            (((low).relativeSplitCoordinatesEquiv (Lₗ(I, hI))).symm c'')) (B p.1) (weak p.2) =
          (Ei p (Lₗ(I, hI))).eval c'' := by
    intro p c''
    have h := IsNormalizedPairingExpansion.sum_splitPoint (low) (hexp' p) c''
    rw [hsum p, hΦeq p] at h
    exact h
  -- Left invariance of the ambient retained part and of the test weak term.
  have hA : ∀ (r : RationalGroupPoints F (fam.M I)) (z : AdelicGroupPoints F G),
      (∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φ lam) lam)
          (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) =
        (∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φ lam) lam) z := by
    intro r z
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    exact (fam.isIwasawaCompact_index hK I).isLeftInvariantUnder_parameterTwist (fam.iU I)
      (fam.l I) (fam.isUnipotentRadical I).1.isUnipotent (hdec.1 lam hlam).1.1 lam _
      (Subgroup.mem_sup_right ⟨r, rfl⟩) z
  have hg : ∀ (r : RationalGroupPoints F (fam.M I)) (z : AdelicGroupPoints F G),
      ΦQ (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) = ΦQ z :=
    fun r z => hΦQ.isAutomorphicOn.1 _ (Subgroup.mem_sup_right ⟨r, rfl⟩) z
  -- Integrability of the coefficient products on `K`.
  have hαβ : ∀ (y₁ : X) (p : Iu × Iv),
      Integrable (fun k => α p.1 y₁ k * starRingEnd ℂ (β p.2 y₁ k)) dk := by
    intro y₁ p
    have hc : Continuous (fun k : K => α p.1 y₁ k * starRingEnd ℂ (β p.2 y₁ k)) :=
      ((hαc p.1).comp (continuous_const.prodMk continuous_id)).mul
        (Complex.continuous_conj.comp ((hβc p.2).comp (continuous_const.prodMk continuous_id)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- The slice of the ambient retained part (the square-integrable slice identity).
  have hAfac : ∀ (y₁ : X) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice y₁ k
          (∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φ lam) lam) m =
        ∑ j, α j y₁ k * B j m := by
    intro y₁ k m
    have h2 := fam.weakShellSquareIntegrableSlice J (K := K) rho hsmooth hcalc hMax hK hrho hMaxM
      hKM I hI (fam.isIwasawaCompact_index hK I) ((low).isIwasawaCompact_index hKM (Lₗ(I, hI)))
      f hf hInv ψ EQ hψ hEQ s φ hdec EL (fun j => EQ' (j, l₀)) (fun j => t (j, l₀))
      (fun j => φ' (j, l₀)) haut (fun j => hEQ' (j, l₀)) (fun j => hdec' (j, l₀)) y₁ k
      (fun j => α j y₁ k) (hψfac y₁ k) (horth I hI EQ s φ hEQ hdec y₁ k)
    have h3 := congrFun h2 m.val
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    exact h3
  exact fam.weakShellAveraging J hK hKM I hI (sc I) (hsc I hI) _ ΦQ hA hg (data I)
    (fun c => IsNormalizedPairingExpansion.sum_splitPoint fam hexp c) B weak
    (fun p => Ei p (Lₗ(I, hI))) hEi α β hαβ hAfac hgslice y c'

end Langlands.Global.StandardParabolicFamily
