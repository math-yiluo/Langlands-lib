import Langlands.Global.AdelicWeakShellTestFactors
import Langlands.Global.AdelicFullSourceBruhatSummandLowerContinuation
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicSpectralTransformInputs
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.AdelicSymmetricFamilyDensity

/-! # Factor decompositions of the weak constant term of an Eisenstein series on a proper shell

Let `E` be a meromorphic family of continuations of the Eisenstein series `E(φ, λ)` induced from
a square-integrable form `φ` on a standard parabolic `P_I`. Assume the weak Bruhat expansion of
the weak constant term of `E(λ)` along a standard parabolic `P_J` on the imaginary axis, finite
expansions of intertwining operators on square-integrable forms, and continuations of lower
Eisenstein series to the imaginary axis. Then, in real coordinates `x` of the imaginary axis of
`P_I`, every function `u₀` on `P_J(F) \ G(𝔸)^1` descending from that weak constant term is
invariant under the adelic points of the unipotent radical of `P_J`, and on the shell of `J`, at
the relative positive split point with coroot coordinates `y`, at `k ∈ K` and at every norm-one
Levi point `m`, it is the half-modulus of `P_J` at the split point times a finite combination
`∑_j α x j y k · E_j(μ_j(x))(m)` of continued Eisenstein series on the Levi `M_J(𝔸)`, induced
from fixed square-integrable forms of standard parabolics of `M_J`, at imaginary parameters
`μ_j(x)` depending real-linearly on `x`. The coefficients are continuous in `(y, k)` and bounded
uniformly for `x` in a bounded set.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

attribute [local instance] isClosedImmersion_p

private local instance weakShellEisAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellEisAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellEisFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance weakShellEisMonoSplit (J : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily J).i.hom.hom.left :=
  (fam.intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.mono
private local instance weakShellEisFintypeWeyl (J : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily J).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily J).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily J).maximalSplit)
private local instance weakShellEisMonoRoot (J : StandardIndex F G fam.i fam.ν)
    (L : StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
      (fam.intrinsicStandardFamily J).ν) :
    Mono (CommGroupScheme.groupHom ((fam.intrinsicStandardFamily J).f L)).hom.hom.left :=
  (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
    (fam.intrinsicStandardFamily J).ν, L.val, (fam.intrinsicStandardFamily J).f L⟩,
    (fam.intrinsicStandardFamily J).isCompatible L⟩ :
    ParabolicRootPresentation ((fam.intrinsicStandardFamily J).p L)
      ((fam.intrinsicStandardFamily J).l L) ((fam.intrinsicStandardFamily J).a L)).mono_groupHom_f

/-! ### Continuity of a parameter power at the lifted split point -/

/-- The lift to `P_I(𝔸)` of the relative split point with coordinates `y` depends continuously
on `y`. -/
theorem continuous_liftedRelativeSplitPoint {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q) :
    Continuous (fun y : fam.relativeSimpleRoots Q → ℝ =>
      ((fam.liftedRelativeSplitPoint hIQ y : fam.positiveSplitComponent I) :
        AdelicGroupPoints F (fam.P I))) := by
  rw [(isClosedEmbedding_map F (fam.P I) G (fam.p I)).isEmbedding.continuous_iff]
  have h : (map F (fam.P I) G (fam.p I)) ∘ (fun y : fam.relativeSimpleRoots Q → ℝ =>
      ((fam.liftedRelativeSplitPoint hIQ y : fam.positiveSplitComponent I) :
        AdelicGroupPoints F (fam.P I))) =
      fun y => map F (fam.P Q) G (fam.p Q)
        (fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm y)) := by
    funext y
    simp only [Function.comp_apply, liftedRelativeSplitPoint, map_splitLift]
  rw [h]
  exact (map F (fam.P Q) G (fam.p Q)).continuous.comp
    ((map F (fam.M Q) (fam.P Q) (fam.l Q)).continuous.comp
      ((positivePointMap F (fam.M Q) (fam.A Q) (fam.a Q)).continuous.comp
        (continuous_subtype_val.comp
          (fam.relativeSplitCoordinatesEquiv Q).symm.continuous)))

/-- A parameter power of `P_I` at the lifted relative split point with coordinates `y` depends
continuously on `y`. -/
theorem continuous_parameterPower_liftedRelativeSplitPoint {I Q : StandardIndex F G fam.i fam.ν}
    (hIQ : I ≤ Q) (ν : ComplexCharacterParameter F (fam.P I)) :
    Continuous (fun y : fam.relativeSimpleRoots Q → ℝ =>
      parameterPower F (fam.P I) ν (fam.liftedRelativeSplitPoint hIQ y).val) :=
  (InducedInnerProductIntegrable.continuous_parameterPower ν).comp
    (fam.continuous_liftedRelativeSplitPoint hIQ)

/-- A normalized relative Levi slice of a finite sum of functions is the sum of the slices. -/
theorem normalizedRelativeLeviSlice_sum (Q : StandardIndex F G fam.i fam.ν) {ιs : Type*}
    [Fintype ιs] (y : fam.relativeSimpleRoots Q → ℝ) {K : Subgroup (AdelicGroupPoints F G)}
    (k : K) (f : ιs → AdelicGroupPoints F G → ℂ) (m : AdelicGroupPoints F (fam.M Q)) :
    fam.normalizedRelativeLeviSlice y k (∑ i, f i) m =
      ∑ i, fam.normalizedRelativeLeviSlice y k (f i) m := by
  simp only [normalizedRelativeLeviSlice, Finset.sum_apply, Finset.mul_sum]

/-! ### The factor decomposition -/

variable (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] closedU

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "M" => fam.M J
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (low).i (low).ν
set_option quotPrecheck false in
local notation "ParamL[" L "]" => ComplexCharacterParameter F ((low).P L)
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "ΓP" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace ΓP
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)
set_option quotPrecheck false in
local notation "hm" => fun y : X => fam.halfModulus J (fam.relativeParabolicSplitPoint J ((e).symm y))
set_option quotPrecheck false in
local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- **Factor decompositions of the weak constant term of an Eisenstein series on a proper
shell.** Assume finite expansions of intertwining operators on square-integrable inducing forms
(`IntertwiningSquareIntegrableExpansionStatement`), Delorme's weak Bruhat expansion (4.3)
(`EisensteinWeakBruhatConstantTermStatement`) and the continuation of Eisenstein series to the
imaginary axis (`EisensteinImaginaryContinuationStatement`). Let `rho` be a closed matrix
embedding of `G`, `K` a maximal compact subgroup of `G(𝔸)` with Iwasawa coverage for the minimal
standard parabolic, such that every `K ∩ M_L(𝔸)` is maximal compact in `M_L(𝔸)` and
`K_M = K ∩ M_J(𝔸)` has Iwasawa coverage for the minimal parabolic of the intrinsic family of
`M_J`. Let `φ` be a square-integrable inducing form for a standard parabolic `P_I`, `r` a root
presentation of `P_I`, and `E` a family meromorphic in coordinates on a domain `DE` containing
the imaginary axis that equals the Eisenstein series `E(φ, λ)` for `r`-regular `λ`. Fix real
coordinates `eI` of the real character parameters of `P_I`, and for every standard index `L` of
the intrinsic family of `M_J` real and complex coordinates `eL L`, `ecL L` of its parameters
that match the imaginary chart.

Then there are a finite type `Iu`, for `j ∈ Iu` a standard index `P j` of the intrinsic family of
`M_J`, a square-integrable inducing form `φL j` for it (for `K_M`, the restricted embedding and
the smooth structure of `M_J`), a family `EL j` meromorphic in coordinates on a domain `DL j`
containing the imaginary axis that equals the Eisenstein series of `φL j` on the regular region
of the standard root presentation, continuous real-linear maps `yL j` from the coordinates of
`P_I` to those of `P j`, coefficients `α x j y k`, and functions `ψ x`, such that: `ψ x` is a weak
constant term along `P_J` (with the infinite part of `K`) of `E` at the imaginary parameter
`i eI(x)`; each `α x j` is continuous on the product of the coroot coordinates `y` of the
relative positive split points and `K`; `α` is bounded uniformly for `x` in a bounded set; and
every function `u₀` on `P_J(F) \ G(𝔸)^1` that descends from `ψ x` is invariant under the
unipotent radical in the shell coordinates and, at the split point with coordinates `y`, at `k`
and at every norm-one Levi point `m`, equals the half-modulus of `P_J` at the split point times
`∑_j α x j y k · EL j (i eL(yL j x)) (m)`. -/
def WeakShellEisensteinFactorsStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  EisensteinWeakBruhatConstantTermStatement →
  EisensteinImaginaryContinuationStatement →
  IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ L : Idx, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  ∀ (hKM : IsIwasawaCompact ((low).p (low).bot) KM) (I : Idx) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ (hKI : IsIwasawaCompact (fam.p I) K)
    (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F (fam.P I) → AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (fam.P I))),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
  ∀ {n : ℕ} (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I)) {nL : IdxL → ℕ}
    (eL : ∀ L : IdxL, (Fin (nL L) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((low).P L))
    (ecL : ∀ L : IdxL, (Fin (nL L) → ℂ) ≃ₗ[ℂ] ParamL[L]),
    (∀ (L : IdxL) (z : Fin (nL L) → ℝ),
      ecL L (fun i => (z i : ℂ) * Complex.I) = imaginaryParameter F ((low).P L) (eL L z)) →
  ∃ (Iu : Type) (_ : Fintype Iu) (P : Iu → IdxL) (φL : Iu → AdelicGroupPoints F M → ℂ)
    (EL : ∀ j, ParamL[P j] → AdelicGroupPoints F M → ℂ) (DL : ∀ j, Set ParamL[P j])
    (yL : ∀ j, (Fin n → ℝ) →L[ℝ] (Fin (nL (P j)) → ℝ))
    (α : (Fin n → ℝ) → Iu → X → K → ℂ) (ψ : (Fin n → ℝ) → AdelicGroupPoints F G → ℂ),
    (∀ j, IsSquareIntegrableInducedForm KM hKM.isCompact rhoM hsM hcM
      ((low).p (P j)) ((low).iU (P j)) ((low).l (P j)) (φL j)) ∧
    (∀ j, Set.range (imaginaryParameter F ((low).P (P j))) ⊆ DL j) ∧
    (∀ j m, IsMeromorphicInCoordinatesOn (fun mu => EL j mu m) (DL j)) ∧
    (∀ j, ∃ R : ℝ, ∀ mu, (root[low, P j]).IsRegularParameter
        ((low).isCompatible (P j)).splitComponent.1.isSplitSubtorus.1
        (low).maximalSplit.isSplitSubtorus.1 R mu →
      EL j mu = ((low).isIwasawaCompact_index hKM (P j)).eisensteinSeries (φL j) mu) ∧
    (∀ x, fam.IsWeakConstantTerm hsmooth Kinf rho J
      (E (imaginaryParameter F (fam.P I) (eI x))) (ψ x)) ∧
    (∀ x j, Continuous (fun p : X × K => α x j p.1 p.2)) ∧
    (∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ B₀, ∀ (j : Iu) (y : X) (k : K), ‖α x j y k‖ ≤ C) ∧
    ∀ (x : Fin n → ℝ) (u₀ : Y → ℂ),
      (∀ h : normOneSubgroup F G, u₀ (LeftCosetSpace.mk ΓP h) = ψ x h.val) →
      (∀ (r : AdelicSubgroupPoints.adelicPoints F G
            (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
          (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J))
          (m : normOneSubgroup F M) (k : K),
        u₀ (fam.characteristicShellCoordinates J hK ((r, (b, m)), k)) =
          u₀ (fam.characteristicShellCoordinates J hK ((1, (b, m)), k))) ∧
      ∀ (y : X) (k : K) (m : normOneSubgroup F M),
        u₀ (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, m)), k)) =
          hm y * ∑ j, α x j y k * EL j (ecL (P j) (fun i => (yL j x i : ℂ) * Complex.I)) m

/-- Proof of `WeakShellEisensteinFactorsStatement`: the weak Bruhat expansion (4.3), the continued
lower Eisenstein expansion of each full-source Bruhat summand, and continuations of the lower
Eisenstein series to the imaginary axis. -/
theorem weakShellEisensteinFactors :
    fam.WeakShellEisensteinFactorsStatement J hK rho hsmooth hcalc := by
  classical
  intro hExp hWB hCont hrho hMax hMaxL hKM I φ hφ hKI r _ _ _ hA hT E DE hDE hEmer hEreg n eI nL
    eL ecL hecL
  have hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K :=
    fam.isIwasawaCompact_index hK _
  obtain ⟨b⟩ := fam.nonempty_standardBruhatConstantTermData I J
  obtain ⟨term, Dw, hDw, hterm, ⟨Rt, hRt⟩, hax⟩ :=
    hWB F G fam I J b K hKI hKmin hMax hMaxL rho hsmooth hrho φ hφ r hA hT E DE hDE hEmer hEreg
  let Lw : b.FullSourceIndex → IdxL := fun w =>
    fam.intrinsicStandardIndex J (b.targetIndex w.val) (b.targetIndex_le w.val)
  have hlc (w : b.FullSourceIndex) :=
    b.fullSourceBruhatSummandLowerContinuation w r hA hT hKmin hKI (fam.isIwasawaCompact_index hK _)
      ((low).isIwasawaCompact_index hKM (Lw w)) rho hsmooth hcalc hExp hMax (hMaxL J) hKM hrho φ hφ
  choose κ hκ v coeff c D Cc R Rl hv hD hco hc hcC _ _ himag hlast using hlc
  have hEc (w : b.FullSourceIndex) := hCont F M ((low).P (Lw w)) ((low).M (Lw w))
    ((low).U (Lw w)) ((low).A (Lw w)) ((low).p (Lw w)) ((low).iU (Lw w)) ((low).l (Lw w))
    ((low).a (Lw w)) (root[low, Lw w]) ((low).isCompatible (Lw w)).splitComponent.1.isSplitSubtorus.1
    (low).maximalSplit.isSplitSubtorus.1 (low).connectedReductive ((low).isUnipotentRadical (Lw w))
    KM ((low).isIwasawaCompact_index hKM (Lw w)) rhoM hsM hcM (hMaxL J)
    (fam.isClosedSubgroup_leviRestrict J rho hrho) (Fintype.card (κ w))
    (fun i => v w ((Fintype.equivFin (κ w)).symm i)) (fun i => hv w _)
  choose Eₗ Dₗ hEₗ using hEc
  let transParam (w : b.FullSourceIndex) :
      ComplexCharacterParameter F (fam.P I) →ₗ[ℂ] ParamL[Lw w] :=
    (fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val)).toLinearMap.comp
      (b.transportedParameter w.val)
  let ofInj (w : b.FullSourceIndex) := LinearEquiv.ofInjective
    (imaginaryParameter F ((low).P (Lw w))) (imaginaryParameter_injective _)
  let codR (w : b.FullSourceIndex) : RealCharacterParameter F (fam.P I) →ₗ[ℝ]
      LinearMap.range (imaginaryParameter F ((low).P (Lw w))) :=
    LinearMap.codRestrict _ (((transParam w).restrictScalars ℝ).comp
      (imaginaryParameter F (fam.P I))) (fun mu => himag w mu)
  let Tw (w : b.FullSourceIndex) : RealCharacterParameter F (fam.P I) →ₗ[ℝ]
      RealCharacterParameter F ((low).P (Lw w)) :=
    (ofInj w).symm.toLinearMap.comp (codR w)
  have hTw (w : b.FullSourceIndex) (mu : RealCharacterParameter F (fam.P I)) :
      imaginaryParameter F ((low).P (Lw w)) (Tw w mu) =
        transParam w (imaginaryParameter F (fam.P I) mu) := by
    have h := congrArg Subtype.val ((ofInj w).apply_symm_apply (codR w mu))
    rw [LinearEquiv.ofInjective_apply] at h
    exact h
  let lam : (Fin n → ℝ) → ComplexCharacterParameter F (fam.P I) := fun x =>
    imaginaryParameter F (fam.P I) (eI x)
  let yL (j : Σ w, κ w) : (Fin n → ℝ) →L[ℝ] (Fin (nL (Lw j.1)) → ℝ) :=
    LinearMap.toContinuousLinearMap ((eL (Lw j.1)).symm.toLinearMap ∘ₗ Tw j.1 ∘ₗ eI.toLinearMap)
  have hyL (j : Σ w, κ w) (x : Fin n → ℝ) :
      ecL (Lw j.1) (fun i => (yL j x i : ℂ) * Complex.I) = transParam j.1 (lam x) := by
    rw [hecL]
    change imaginaryParameter F _ ((eL (Lw j.1)) ((eL (Lw j.1)).symm (Tw j.1 (eI x)))) = _
    rw [LinearEquiv.apply_symm_apply, hTw]
  let pp (w : b.FullSourceIndex) (x : Fin n → ℝ) (y : X) : ℂ :=
    parameterPower F (fam.P (b.targetIndex w.val)) (b.transportedParameter w.val (lam x))
      (fam.liftedRelativeSplitPoint (b.targetIndex_le w.val) y).val
  have hpp (w : b.FullSourceIndex) (x : Fin n → ℝ) (y : X) : ‖pp w x y‖ = 1 :=
    b.norm_splitWeylCharacter_imaginary w.val (eI x)
      ⟨_, fam.relativeParabolicSplitPoint_mem J ((e).symm y)⟩
  let α : (Fin n → ℝ) → (Σ w, κ w) → X → K → ℂ := fun x j y k =>
    pp j.1 x y * (coeff j.1 j.2 (lam x) * c j.1 j.2 k)
  have hcoeffc (w : b.FullSourceIndex) (a : κ w) : Continuous (fun x => coeff w a (lam x)) := by
    obtain ⟨-, hcon⟩ := BoundedWavePacket.isOpen_and_continuousOn_of_isMeromorphicInCoordinatesOn
      ((imaginaryParameter F (fam.P I)).comp eI.toLinearMap) (hco w a)
    have huniv : {x : Fin n → ℝ | (imaginaryParameter F (fam.P I)).comp eI.toLinearMap x ∈ D w} =
        univ :=
      eq_univ_of_forall fun x => hD w ⟨eI x, rfl⟩
    rw [huniv] at hcon
    exact continuousOn_univ.mp hcon
  refine ⟨Σ w, κ w, inferInstance, fun j => Lw j.1, fun j => v j.1 j.2,
    fun j => Eₗ j.1 (Fintype.equivFin (κ j.1) j.2), fun j => Dₗ j.1, yL, α,
    fun x => ∑ w, term w (lam x), fun j => hv j.1 j.2, fun j => (hEₗ j.1).1,
    fun j m => (hEₗ j.1).2.1 _ m, fun j => ?_, fun x => (hax (eI x)).2, fun x j => ?_,
    fun B₀ hB₀ => ?_, fun x u₀ hu => ?_⟩
  · obtain ⟨R', hR'⟩ := (hEₗ j.1).2.2 (Fintype.equivFin (κ j.1) j.2)
    refine ⟨R', fun mu hmu => ?_⟩
    have h := hR' mu hmu
    simp only [Equiv.symm_apply_apply] at h
    exact h
  · exact ((fam.continuous_parameterPower_liftedRelativeSplitPoint (b.targetIndex_le j.1.val)
      (b.transportedParameter j.1.val (lam x))).comp continuous_fst).mul
      (continuous_const.mul ((hc j.1 j.2).comp continuous_snd))
  · have hb (j : Σ w, κ w) : ∃ C : ℝ, ∀ x ∈ closure B₀, ‖coeff j.1 j.2 (lam x)‖ ≤ C :=
      hB₀.isCompact_closure.exists_bound_of_continuousOn (hcoeffc j.1 j.2).continuousOn
    choose Cb hCb using hb
    refine ⟨∑ j, max (Cb j) 0 * max (Cc j.1) 0,
      Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (le_max_right _ _),
      fun x hx j y k => ?_⟩
    have h1 : ‖coeff j.1 j.2 (lam x)‖ ≤ max (Cb j) 0 :=
      (hCb j x (subset_closure hx)).trans (le_max_left _ _)
    have h2 : ‖c j.1 j.2 k‖ ≤ max (Cc j.1) 0 := (hcC j.1 j.2 k).trans (le_max_left _ _)
    calc ‖α x j y k‖ = ‖pp j.1 x y‖ * (‖coeff j.1 j.2 (lam x)‖ * ‖c j.1 j.2 k‖) := by
          simp only [α, norm_mul]
      _ ≤ 1 * (max (Cb j) 0 * max (Cc j.1) 0) := by
          rw [hpp]
          gcongr
      _ = max (Cb j) 0 * max (Cc j.1) 0 := one_mul _
      _ ≤ ∑ j, max (Cb j) 0 * max (Cc j.1) 0 :=
          Finset.single_le_sum (f := fun j : Σ w, κ w => max (Cb j) 0 * max (Cc j.1) 0)
            (fun j _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ j)
  · have hψ := (hax (eI x)).2
    refine ⟨fun r' b' m k => fam.characteristicShellCoordinates_radical_invariant J hK _
      (fun u g => hψ.isAutomorphicOn.1 _ (Subgroup.mem_sup_left ⟨u, rfl⟩) g) u₀ hu r' b' m k,
      fun y k m => ?_⟩
    rw [fam.characteristicShellCoordinates_eq_halfModulus_mul_slice J hK _ u₀ hu y k m,
      ← fam.normalizedRelativeLeviSlice_eq_slice_zero J y k _ m.val]
    congr 1
    rw [fam.normalizedRelativeLeviSlice_sum J y k, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hEreg' (a : κ w) : ∃ R : ℝ, ∀ mu, (root[low, Lw w]).IsRegularParameter
        ((low).isCompatible (Lw w)).splitComponent.1.isSplitSubtorus.1
        fam.maximalSplit.isSplitSubtorus.1 R mu →
        Eₗ w (Fintype.equivFin (κ w) a) mu =
          ((low).isIwasawaCompact_index hKM (Lw w)).eisensteinSeries (v w a) mu := by
      obtain ⟨R', hR'⟩ := (hEₗ w).2.2 (Fintype.equivFin (κ w) a)
      refine ⟨R', fun mu hmu => ?_⟩
      have h := hR' mu hmu
      simp only [Equiv.symm_apply_apply] at h
      exact h
    rw [hlast w (term w) Dw (fun a => Eₗ w (Fintype.equivFin (κ w) a)) (Dₗ w) (hterm w)
      ⟨Rt, fun l hl => hRt l hl w⟩ (fun a m => (hEₗ w).2.1 _ m) hEreg' (lam x)
      (hDw ⟨eI x, rfl⟩) (hD w ⟨eI x, rfl⟩) ((hEₗ w).1 (himag w (eI x))) y k m.val,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = pp w x y * (coeff w a (lam x) * c w a k) *
        Eₗ w (Fintype.equivFin (κ w) a) (ecL (Lw w) (fun i => (yL ⟨w, a⟩ x i : ℂ) * Complex.I))
          m.val
    rw [hyL ⟨w, a⟩ x]
    ring

end Langlands.Global.StandardParabolicFamily
