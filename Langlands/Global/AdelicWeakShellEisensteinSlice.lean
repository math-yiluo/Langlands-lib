import Langlands.Global.AdelicWeakShellEisensteinFactors

/-! # The slice identity of the weak constant term of an Eisenstein series on a proper shell

Under the hypotheses of `WeakShellEisensteinFactorsStatement` (module
`Langlands.Global.AdelicWeakShellEisensteinFactors`), the weak constant term `ψ x` of the
continued Eisenstein series `E(i eI(x))` along a standard parabolic `P_J` can be chosen so that,
in addition to all conclusions of that statement, its normalized relative Levi slice at the
relative positive split point with coroot coordinates `y` and at `k ∈ K` is, as a function on all
of `M_J(𝔸)`, the finite combination `∑_j α x j y k · E_j(μ_j(x))` of continued Eisenstein series of
the Levi `M_J` at imaginary parameters. A weak constant term along a parabolic of `M_J` is a
statement about a function on all of `M_J(𝔸)`, so this full identity, not only its value at
norm-one Levi points, is what identifies weak constant terms of the slice.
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

private local instance weakShellEisSliceAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellEisSliceAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellEisSliceFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance weakShellEisSliceMonoSplit (J : StandardIndex F G fam.i fam.ν) :
    Mono (fam.intrinsicStandardFamily J).i.hom.hom.left :=
  (fam.intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.mono
private local instance weakShellEisSliceFintypeWeyl (J : StandardIndex F G fam.i fam.ν) :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily J).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily J).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily J).maximalSplit)
private local instance weakShellEisSliceMonoRoot (J : StandardIndex F G fam.i fam.ν)
    (L : StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
      (fam.intrinsicStandardFamily J).ν) :
    Mono (CommGroupScheme.groupHom ((fam.intrinsicStandardFamily J).f L)).hom.hom.left :=
  (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
    (fam.intrinsicStandardFamily J).ν, L.val, (fam.intrinsicStandardFamily J).f L⟩,
    (fam.intrinsicStandardFamily J).isCompatible L⟩ :
    ParabolicRootPresentation ((fam.intrinsicStandardFamily J).p L)
      ((fam.intrinsicStandardFamily J).l L) ((fam.intrinsicStandardFamily J).a L)).mono_groupHom_f

/-! ### The full slice identity -/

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

/-- **The slice identity of the weak constant term of an Eisenstein series on a shell.**
The hypotheses are those of `WeakShellEisensteinFactorsStatement`: finite expansions of
intertwining operators on square-integrable inducing forms
(`IntertwiningSquareIntegrableExpansionStatement`), Delorme's weak Bruhat expansion (4.3)
(`EisensteinWeakBruhatConstantTermStatement`), the continuation of Eisenstein series to the
imaginary axis (`EisensteinImaginaryContinuationStatement`), a closed matrix embedding `rho`, a
maximal compact subgroup `K` with Iwasawa coverage for the minimal standard parabolic whose
preimages in all standard Levi factors are maximal compact, Iwasawa coverage `hKM` of
`K_M = K ∩ M_J(𝔸)` for the minimal parabolic of the intrinsic family of `M_J`, a
square-integrable inducing form `φ` of `P_I`, a root presentation `r` of `P_I`, a family `E`
meromorphic in coordinates on a domain containing the imaginary axis that equals `E(φ, λ)` for
`r`-regular `λ`, and coordinates `eI`, `eL`, `ecL` matching the imaginary charts.

The conclusion is that of `WeakShellEisensteinFactorsStatement` with one more clause: for every
`x`, every `y`, every `k ∈ K` and every point `m` of `M_J(𝔸)` (not only of norm one), the
normalized relative Levi slice of `ψ x` at `y`, `k` and `m` is
`∑_j α x j y k · EL j (i eL(yL j x)) (m)`. -/
def WeakShellEisensteinSliceStatement : Prop :=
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
    (∀ (x : Fin n → ℝ) (y : X) (k : K) (m : AdelicGroupPoints F M),
      fam.normalizedRelativeLeviSlice y k (ψ x) m =
        ∑ j, α x j y k * EL j (ecL (P j) (fun i => (yL j x i : ℂ) * Complex.I)) m) ∧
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

/-- Proof of `WeakShellEisensteinSliceStatement`: the construction of `weakShellEisensteinFactors`
(the weak Bruhat expansion (4.3), the continued lower Eisenstein expansion of each full-source
Bruhat summand, and continuations of the lower Eisenstein series to the imaginary axis), with the
slice identity proved at every point of `M_J(𝔸)` and then specialized to norm-one points. -/
theorem weakShellEisensteinSlice :
    fam.WeakShellEisensteinSliceStatement J hK rho hsmooth hcalc := by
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
  have hfull (x : Fin n → ℝ) (y : X) (k : K) (m : AdelicGroupPoints F M) :
      fam.normalizedRelativeLeviSlice y k (∑ w, term w (lam x)) m =
        ∑ j : (Σ w, κ w), α x j y k * Eₗ j.1 (Fintype.equivFin (κ j.1) j.2)
          (ecL (Lw j.1) (fun i => (yL j x i : ℂ) * Complex.I)) m := by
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
      (hDw ⟨eI x, rfl⟩) (hD w ⟨eI x, rfl⟩) ((hEₗ w).1 (himag w (eI x))) y k m,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = pp w x y * (coeff w a (lam x) * c w a k) *
        Eₗ w (Fintype.equivFin (κ w) a) (ecL (Lw w) (fun i => (yL ⟨w, a⟩ x i : ℂ) * Complex.I)) m
    rw [hyL ⟨w, a⟩ x]
    ring
  refine ⟨Σ w, κ w, inferInstance, fun j => Lw j.1, fun j => v j.1 j.2,
    fun j => Eₗ j.1 (Fintype.equivFin (κ j.1) j.2), fun j => Dₗ j.1, yL, α,
    fun x => ∑ w, term w (lam x), fun j => hv j.1 j.2, fun j => (hEₗ j.1).1,
    fun j m => (hEₗ j.1).2.1 _ m, fun j => ?_, fun x => (hax (eI x)).2, fun x j => ?_,
    fun B₀ hB₀ => ?_, hfull, fun x u₀ hu => ?_⟩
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
      ← fam.normalizedRelativeLeviSlice_eq_slice_zero J y k _ m.val, hfull x y k m.val]

end Langlands.Global.StandardParabolicFamily
