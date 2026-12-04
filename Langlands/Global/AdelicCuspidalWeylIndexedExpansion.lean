import Langlands.Global.AdelicCuspidalWeylIndex
import Langlands.Global.AdelicCuspidalInducingWeylExpansion

/-! # The cuspidal Weyl expansion indexed by the Weyl classes matching both Levis

The convergent constant-term expansion of an Eisenstein series tested against
cusp forms on the target Levi, with its full-source terms indexed exactly once
by each Weyl class carrying the simple roots of the source Levi onto those of the
target Levi. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj BigOperators

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RationalPointFamily RealTorusSpace Langlands.Group.RelativeWeylIndexing

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The source-labelled convergent expansion with distinct Weyl classes.
The full-source terms range over exactly the Weyl classes carrying the simple
roots of the source Levi onto the simple roots of the target Levi. -/
def EisensteinCuspidalTestIndexedIntertwiningExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓕 : StandardParabolicFamily F G) [Fintype (relativeWeylGroup 𝓕.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (𝓕.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G 𝓕.i 𝓕.ν, IsMaximalCompactSubgroup F (𝓕.M J)
      (K.comap (AdelicGroupPoints.map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G 𝓕.i 𝓕.ν) (φ : AdelicGroupPoints F G → ℂ),
        𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
        ∀ J : StandardIndex F G 𝓕.i 𝓕.ν,
          ∃ (k : ℕ) (I' : Fin k → StandardIndex F G 𝓕.i 𝓕.ν)
            (f : ∀ t, 𝓕.P (I' t) ⟶ 𝓕.P I) (n : Fin k → normalizerPoints 𝓕.i)
            (c : ∀ t, 𝓕.M J ⟶ 𝓕.M (I' t)) (π : Fin k → (𝓕.P J ⟶ 𝓕.M J))
            (φ' : Fin k → AdelicGroupPoints F G → ℂ),
            (∀ t, I' t ≤ I ∧ φ' t = 𝓕.constantTerm (I' t) φ) ∧
            (∀ t, f t ≫ 𝓕.p I = 𝓕.p (I' t)) ∧
            (∀ t, IsWeylConjugation (𝓕.p (I' t)) (𝓕.l (I' t)) (𝓕.p J) (𝓕.l J) (n t).val
              (c t)) ∧
            (∀ t, 𝓕.l J ≫ π t = 𝟙 (𝓕.M J)) ∧
            (∀ t, ∀ α ∈ I.val, schemeWeylCharacterAction 𝓕.i (QuotientGroup.mk (n t)) α ∈
              positiveRelativeRoots 𝓕.i 𝓕.ν) ∧
            (∀ t, 𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho (I' t)
              (φ' t)) ∧
            Function.Injective (fun t => (QuotientGroup.mk (n t) : relativeWeylGroup 𝓕.i)) ∧
            (∀ w : relativeWeylGroup 𝓕.i, schemeWeylCharacterAction 𝓕.i w⁻¹ '' J.val = I.val ↔
              ∃ t, I' t = I ∧ (QuotientGroup.mk (n t) : relativeWeylGroup 𝓕.i) = w) ∧
            ∃ R : ℝ, ∀ lam, (𝓕.rootPresentation I).IsRegularParameter
                (𝓕.isCompatible I).splitComponent.isCentralSplitTorus.1.1
                𝓕.maximalSplit.isSplitSubtorus.1 R lam →
              ∀ ψ, 𝓕.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J ψ → ∀ g,
                𝓕.leviPairing J (𝓕.constantTerm J
                    ((𝓕.isIwasawaCompact_of_minimal h₀ I).eisensteinSeries φ lam)) g ψ =
                  ∑ t, 𝓕.leviPairing J (𝓕.constantTerm J
                    ((𝓕.isIwasawaCompact_of_minimal h₀ (I' t)).intertwiningIntegral
                      (𝓕.iU (I' t)) (𝓕.iU J ≫ 𝓕.p J) (n t).val (φ' t)
                      (parameterRestrict (f t) lam))) g ψ

set_option maxHeartbeats 4000000 in
/-- **The tested constant-term formula with exact Weyl indexing** (Bernstein–Lapid, §6.10,
(6.17)–(6.18), tested by the pairings of (6.8)):
`EisensteinCuspidalTestIndexedIntertwiningExpansionStatement`. The terms are the
minimal double coset representatives `v ∈ W_J \ W / W_I` whose Bruhat piece has full target
`P_J`; for such `v` the source is `P_{I_v}`, the inducing function is `C_{I_v} φ` and the term is
the intertwining integral `[M(v, λ|) C_{I_v} φ]_{vλ}`. -/
theorem eisensteinCuspidalTestIndexedIntertwiningExpansion :
    EisensteinCuspidalTestIndexedIntertwiningExpansionStatement := by
  have hGLU : GeometricLemmaUnfoldingStatement := geometricLemmaUnfolding
  intro F _ _ G _ _ _ fam _ _ K h₀ hKmax hKlevi N d rho hsmooth hrho I φ hφ J
  classical
  let hK := fam.isIwasawaCompact_of_minimal h₀ I
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := fam.maximalSplit.isSplitSubtorus.1
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  -- the Coxeter system of the relative Weyl group and the Bruhat data
  obtain ⟨-, hSfin, CM, cs, hcs⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  let PI := fam.simpleRootsOfIndex I
  let PJ := fam.simpleRootsOfIndex J
  have hPI : rootSet fam.i fam.ν PI = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hPJ : rootSet fam.i fam.ν PJ = J.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
  obtain ⟨lift, hlift, -, hreps⟩ :=
    fam.exists_standardBruhatRepresentatives cs PI PJ I J 1 hcs hPI hPJ
  let Wm := {v : relativeWeylGroup fam.i // IsMinimal cs PJ PI v}
  let Iv : Wm → StandardIndex F G fam.i fam.ν :=
    fun v => fam.indexOfSimpleRoots (intersectionSubset cs PJ PI v.val)
  let Jv : Wm → StandardIndex F G fam.i fam.ν :=
    fun v => fam.indexOfSimpleRoots (intersectionSubset cs PI PJ v.val⁻¹)
  have hpiece : ∀ v : Wm, Nonempty (StandardParabolicFamily.StandardBruhatPiece fam I J (Iv v)
      (Jv v) (lift v)) := by
    intro v
    have hv : (QuotientGroup.mk (lift v) : relativeWeylGroup fam.i) = v.val := hlift v
    have hmin : IsMinimal cs PJ PI (QuotientGroup.mk (lift v) : relativeWeylGroup fam.i) := by
      rw [hv]; exact v.property
    have h := fam.standardBruhatPiece (lift v) cs PI PJ hcs hmin
    rw [fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_simpleRootsOfIndex J]
      at h
    simp only [hv] at h
    exact h
  let piece := fun v : Wm => (hpiece v).some
  have instF : ∀ v : Wm,
      IsClosedImmersion ((piece v).source.inclusion ≫ fam.p I).hom.hom.left := fun v => by
    rw [(piece v).source.inclusion_comp]
    exact (fam.isCompatible (Iv v)).parabolic.isClosedSubgroup
  have instFU : ∀ v : Wm, IsClosedImmersion
      (fam.iU (Iv v) ≫ (piece v).source.inclusion ≫ fam.p I).hom.hom.left := fun v => by
    rw [(piece v).source.inclusion_comp]
    exact fam.closedU (Iv v)
  have instGV : ∀ v : Wm, IsClosedImmersion
      (fam.iU (Jv v) ≫ (piece v).target.inclusion ≫ fam.p J).hom.hom.left := fun v => by
    rw [(piece v).target.inclusion_comp]
    exact fam.closedU (Jv v)
  have hK0' : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K := by
    have h0 : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
      Subtype.ext (rootSet_empty fam.i fam.ν)
    rw [h0]
    exact h₀
  -- the constant-term formula (6.17) in the range of convergence
  have hconst := eisensteinConstantTerm_of_convergence_of_unfolding eisensteinAbsoluteConvergence
    hGLU F G (fam.P I) (fam.M I) (fam.U I) (fam.P J) (fam.U J) (fam.A I) (fam.p I) (fam.iU I)
    (fam.l I) (fam.a I) r hA hT (fam.p J) (fam.iU J) Wm (fun v => (lift v).val)
    (fun v => fam.P (Iv v)) (fun v => fam.U (Iv v)) (fun v => fam.P (Jv v)) (fun v => fam.U (Jv v))
    (fun v => (piece v).source.inclusion) (fun v => fam.iU (Iv v))
    (fun v => (piece v).target.inclusion) (fun v => fam.iU (Jv v))
    fam.connectedReductive (fam.isUnipotentRadical I) (fam.isCompatible J).parabolic
    (fam.isUnipotentRadical J) hreps
    (fun v => by rw [(piece v).source.inclusion_comp]; exact (fam.isCompatible (Iv v)).parabolic)
    (fun v => fam.isUnipotentRadical (Iv v))
    (fun v => by rw [(piece v).target.inclusion_comp]; exact (fam.isCompatible (Jv v)).parabolic)
    (fun v => fam.isUnipotentRadical (Jv v)) (fun v => (piece v).geometry) K hK
    (fun v => ((piece v).iwasawa K hK0').1) rho hsmooth
    (adelicDifferentialCommutator_of_smooth F G hsmooth) φ hKmax hrho hφ
  obtain ⟨R₀, hR₀⟩ := hconst
  have hIv_le : ∀ v : Wm, Iv v ≤ I := fun v => by
    have h := (fam.indexOfSimpleRoots_le _ _).mpr (intersectionSubset_subset cs PJ PI v.val)
    rwa [fam.indexOfSimpleRoots_simpleRootsOfIndex] at h
  have hAutv : ∀ v : Wm,
      fam.IsAutomorphicOn hsmooth Kinf rho (Iv v) (fam.constantTerm (Iv v) φ) := fun v => constantTermAutomorphy F G fam Kinf rho hsmooth hrho I (Iv v) (hIv_le v) φ hφ
  -- the terms: the representatives whose Bruhat piece has full target
  let FullV := {v : Wm // J = Jv v}
  have hdata := fun v : FullV => fam.fullPiece_weylData (piece v.1) v.2
  choose cv πv hπv hWv using hdata
  let e := Fintype.equivFin FullV
  -- the pieces and their coset series
  let Pint : ComplexCharacterParameter F (fam.P I) → Wm → AdelicGroupPoints F G → ℂ :=
    fun lam v =>
      ((piece v).iwasawa K hK0').1.intertwiningIntegral (fam.iU (Iv v))
        (fam.iU (Jv v) ≫ (piece v).target.inclusion ≫ fam.p J) (lift v).val
        (subgroupConstantTerm F (fam.iU (Iv v) ≫ (piece v).source.inclusion ≫ fam.p I) φ)
        (parameterRestrict (piece v).source.inclusion lam)
  let S : ComplexCharacterParameter F (fam.P I) → Wm → AdelicGroupPoints F G → ℂ :=
    fun lam v y =>
      ∑' c : RelativeRationalCosets F ((piece v).target.inclusion ≫ fam.p J) (fam.p J),
        Pint lam v ((c.out : AdelicGroupPoints F G) * y)
  suffices key : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ ψ, fam.IsLeviCuspForm Kinf rho J ψ → ∀ g,
        (∀ v, Integrable (fam.leviPairingIntegrand J (S lam v) g ψ)
          (normOneRationalQuotientHaarMeasure F (fam.M J))) ∧
        (∀ v, ¬ J = Jv v → fam.leviPairing J (S lam v) g ψ = 0) ∧
        (∀ v : FullV, S lam v.1 = Pint lam v.1) by
    obtain ⟨R, hR⟩ := key
    refine ⟨Fintype.card FullV, fun t => Iv (e.symm t).1,
      fun t => (piece (e.symm t).1).source.inclusion, fun t => lift (e.symm t).1,
      fun t => cv (e.symm t), fun t => πv (e.symm t),
      fun t => fam.constantTerm (Iv (e.symm t).1) φ,
      fun t => ⟨hIv_le (e.symm t).1, rfl⟩,
      fun t => (piece (e.symm t).1).source.inclusion_comp, fun t => hWv (e.symm t),
      fun t => hπv (e.symm t), fun t α hα => ?_, fun t => hAutv (e.symm t).1,
      ?_, ?_, max R R₀, fun lam hlam ψ hψ g => ?_⟩
    · -- positivity of the minimal representatives on the simple roots of `I`
      rw [show (QuotientGroup.mk (lift (e.symm t).1) : relativeWeylGroup fam.i) =
        (e.symm t).1.val from hlift _]
      have hα' : α ∈ rootSet fam.i fam.ν PI := by rw [hPI]; exact hα
      obtain ⟨a, ha, rfl⟩ := hα'
      have hlen := ((minimalityLengthCriterion_proof cs PJ PI _).mp (e.symm t).1.2).2 a ha
      exact (hcs.2.2.1 _ a).mp hlen
    · intro s t hEq
      apply e.symm.injective
      apply Subtype.ext
      apply Subtype.ext
      exact (hlift (e.symm s).val).symm.trans (hEq.trans (hlift (e.symm t).val))
    · intro w
      let b : fam.StandardBruhatConstantTermData I J := ⟨CM, cs, hcs, lift, hlift⟩
      let eW := b.equalLeviIndexEquivMatchingRoots
      constructor
      · intro hw
        let z := eW.symm ⟨w, hw⟩
        let t : FullV := ⟨z.val.val, z.property.symm⟩
        refine ⟨e t, ?_, ?_⟩
        · simp only [e.symm_apply_apply]
          exact z.val.property
        · simp only [e.symm_apply_apply]
          exact (hlift t.val).trans (congrArg Subtype.val (eW.apply_symm_apply ⟨w, hw⟩))
      · rintro ⟨t, hsrc, ht⟩
        have hwt : (e.symm t).val.val = w := (hlift (e.symm t).val).symm.trans ht
        have he := (b.fullEndpoints_iff (e.symm t).val).mp ⟨hsrc, (e.symm t).property.symm⟩
        rwa [hwt] at he
    · obtain ⟨hSint, hProper, hFull⟩ := hR lam
        (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left R R₀) hlam) ψ hψ g
      have hCE : fam.constantTerm J (hK.eisensteinSeries φ lam) = ∑ v, S lam v := by
        funext y
        rw [Finset.sum_apply]
        exact (hR₀ lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
          (le_max_right R R₀) hlam) y).2.2
      have h0 : ∑ v : {v : Wm // ¬ J = Jv v}, fam.leviPairing J (S lam v.1) g ψ = 0 :=
        Finset.sum_eq_zero (fun v _ => hProper v.1 v.2)
      rw [hCE, fam.leviPairing_finsetSum_of_integrable J Finset.univ (S lam) ψ g
        (fun v _ => hSint v),
        ← Fintype.sum_subtype_add_sum_subtype (fun v : Wm => J = Jv v)
          (fun v => fam.leviPairing J (S lam v) g ψ), h0, add_zero,
        ← Equiv.sum_comp e.symm (fun v : FullV => fam.leviPairing J (S lam v.1) g ψ)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hinv : IsLeftInvariantUnder F G
          (parabolicUnipotentImage F (fam.p (Iv (e.symm t).1)) (fam.iU (Iv (e.symm t).1)))
          (fam.constantTerm (Iv (e.symm t).1) φ) := by
        rintro _ ⟨y, rfl⟩ x
        exact (hAutv (e.symm t).1).1 _ (Subgroup.mem_sup_left ⟨y, rfl⟩) x
      rw [hFull, fam.constantTerm_intertwiningIntegral _ _ hinv]
      exact congrArg (fun f => fam.leviPairing J f g ψ)
        (fam.fullPiece_intertwiningIntegral_eq (piece (e.symm t).1) (e.symm t).2
          ((piece (e.symm t).1).iwasawa K hK0').1 _ φ lam)
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · -- rank zero: `G(𝔸)` is a point, every standard index is the empty one, so every piece has
    -- full target, and every pairing integrand is integrable
    subst hN0
    have hsub : Subsingleton (AdelicGroupPoints F G) :=
      ⟨fun _ _ => (RepresentationGrowth.isClosedEmbedding_adelicMatrix F G rho hrho).injective
        (Units.ext (Matrix.ext fun i => Fin.elim0 i))⟩
    have hratsub : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :=
      ⟨fun a b => ((rational_injective F G).comp
        (Langlands.GroupScheme.GaloisPointComparison.rationalCoeffEquiv F G).injective)
        (Subsingleton.elim _ _)⟩
    have hWsub : ∀ a b : relativeWeylGroup fam.i, a = b := by
      intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [Subsingleton.elim x y]
    have hempty : IsEmpty (SimpleRoot fam.i fam.ν) := ⟨fun a => by
      have h := cs.length_simple a
      rw [hWsub (cs.simple a) 1, cs.length_one] at h
      exact zero_ne_one h⟩
    have hidx : ∀ A B : StandardIndex F G fam.i fam.ν, A = B := fun A B =>
      Subtype.ext (Set.ext fun α =>
        ⟨fun h => (hempty.false ⟨α, A.2 h⟩).elim, fun h => (hempty.false ⟨α, B.2 h⟩).elim⟩)
    have hint0 : ∀ (f : AdelicGroupPoints F G → ℂ) (test : AdelicGroupPoints F (fam.M J) → ℂ)
        (g : AdelicGroupPoints F G), Integrable (fam.leviPairingIntegrand J f g test)
          (normOneRationalQuotientHaarMeasure F (fam.M J)) := by
      intro f test g
      have hcJ := fam.isCompatible J
      have hjc : IsClosedSubgroup (fam.l J ≫ fam.p J) :=
        hcJ.levi.isClosedSubgroup.comp hcJ.parabolic.isClosedSubgroup
      have : IsClosedImmersion (fam.l J ≫ fam.p J).hom.hom.left := hjc
      have : IsAffine (fam.M J).X.left := isAffine_of_isAffineHom (fam.l J ≫ fam.p J).hom.hom.left
      have hMsub : Subsingleton (AdelicGroupPoints F (fam.M J)) :=
        ⟨fun a b => (isClosedEmbedding_map F (fam.M J) G (fam.l J ≫ fam.p J)).injective
          (Subsingleton.elim _ _)⟩
      have hQsub : Subsingleton (NormOneRationalQuotient F (fam.M J)) := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ a
        obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective _ b
        rw [Subsingleton.elim x y]⟩
      have hconst : fam.leviPairingIntegrand J f g test =
          fun _ => fam.leviPairingIntegrand J f g test (LeftCosetSpace.mk _ 1) :=
        funext fun q => congrArg _ (Subsingleton.elim q _)
      rw [hconst]
      exact integrable_const _
    refine ⟨R₀, fun lam _ ψ _ g => ⟨fun v => hint0 _ _ _, fun v hv => (hv (hidx _ _)).elim,
      fun v => funext fun y => ?_⟩⟩
    exact fam.fullPiece_series (piece v.1).target v.2 (Pint lam v.1)
      (fun x _ z => by rw [Subsingleton.elim (x * z) z]) y
  · -- positive rank: the majorant of the Eisenstein series, the rapid decay of cusp forms, and
    -- the vanishing of the tests of the pieces with proper target
    have hφc : Continuous φ := hφ.2.1.1
    have hφinv := hφ.1
    have hφgrowth := hφ.2.2.2.2
    obtain ⟨R₁, hmaj⟩ := eisensteinGlobalMajorant F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
      (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT fam.connectedReductive
      (fam.isUnipotentRadical I) hK rho hN hrho φ hφinv hφgrowth
    have hJv_le : ∀ v : Wm, Jv v ≤ J := fun v => by
      have h := (fam.indexOfSimpleRoots_le _ _).mpr (intersectionSubset_subset cs PI PJ v.val⁻¹)
      rwa [fam.indexOfSimpleRoots_simpleRootsOfIndex] at h
    refine ⟨R₁, fun lam hlam ψ hψ g => ?_⟩
    obtain ⟨b, dd, hb, hb0, hdd, hbound⟩ := hmaj lam hlam
    have hPP := fun v : Wm => fam.pieceIntegral_properties hGLU (piece v) hK
      ((piece v).iwasawa K hK0').1 rho hN hφc hφinv lam b dd hb hb0 hdd hbound
    obtain ⟨B, hB0, hBdecay⟩ :=
      leviCuspFormRapidDecay F G fam K hKmax h₀ hKlevi rho hN hrho J ψ hψ dd hdd
    have htc : Continuous ψ := hψ.1.2.1.1
    have hti : IsLeftInvariantUnder F (fam.M J) (rationalSubgroup F (fam.M J)) ψ := hψ.1.1
    -- pieces with full target
    have hdomFull : ∀ v : FullV, Pint lam v.1 ∈ fam.leviPairingDomain J ψ := by
      intro v g'
      obtain ⟨C, hC, hCb⟩ := (hPP v.1).2.2.2.1
      have hle : rationalImage F (fam.l J ≫ fam.p J) ≤
          rationalImage F ((piece v.1).target.inclusion ≫ fam.p J) := by
        refine (rationalImage_comp_le (fam.l J) (fam.p J)).trans
          (rationalImage_le_of_range_le _ _ ?_)
        rw [(piece v.1).target.inclusion_comp, ← v.2]
      exact StandardParabolicFamily.weightedLeviPairingIntegrability fam J rho hN (Pint lam v.1)
        (hPP v.1).2.2.1 (fun z hz x => (hPP v.1).2.2.2.2 z (hle hz) x) C dd hC hdd hCb ψ htc hti
        ⟨B, hB0, hBdecay⟩ g'
    have hS_full : ∀ v : FullV, S lam v.1 = Pint lam v.1 := fun v => funext fun y =>
      fam.fullPiece_series (piece v.1).target v.2 (Pint lam v.1) (hPP v.1).2.2.2.2 y
    -- pieces with proper target
    have hΦc : Continuous (hK.parameterTwist φ lam) := hK.continuous_parameterTwist hφc lam
    have hΦP := (fam.parameterTwist_isLeftInvariant hK hφinv lam).2
    have hVn : (SubgroupFunctor.range (fam.iU J)).IsNormal := (fam.isUnipotentRadical J).1.isNormal
    have hcpt := fam.compactSpace_radicalRationalQuotient J
    obtain ⟨Cabs, hCabs0, hCabs⟩ := eisensteinBruhatAbsoluteBound (fam.p I) (fam.p J) (fam.iU J)
      (fun v : Wm => (lift v).val)
      (fun v => rationalImage F ((piece v).target.inclusion ≫ fam.p J)) rho hN hreps
      (fun v => (piece v).geometry.rationalImage_right) hVn hcpt (hK.parameterTwist φ lam) hΦc
      hΦP b dd hb hb0 hdd hbound
    have hAbs : ∀ v : Wm, ∀ y, ∑' c : RelativeRationalCosets F
        ((piece v).target.inclusion ≫ fam.p J) (fam.p J),
        ‖Pint lam v ((c.out : AdelicGroupPoints F G) * y)‖ₑ ≤
          ENNReal.ofReal (Cabs * RepresentationGrowth.adelicHeight F G rho y ^ dd) := by
      intro v y
      refine (ENNReal.tsum_le_tsum fun c => ?_).trans (hCabs y v)
      have h1 : Pint lam v ((c.out : AdelicGroupPoints F G) * y) =
          stabilizerIntegral (fam.p I) (fam.p J) (fam.iU J) (innerAdelicPoint F G (lift v).val)
            (hK.parameterTwist φ lam) ((c.out : AdelicGroupPoints F G) * y) := (hPP v).2.1 _
      rw [h1]
      exact enorm_integral_le_lintegral_enorm _
    have hCTinv : ∀ v : Wm, IsLeftInvariantUnder F G
        (parabolicUnipotentImage F (fam.p (Iv v)) (fam.iU (Iv v)))
        (fam.constantTerm (Iv v) φ) := by
      intro v
      rintro _ ⟨y, rfl⟩ x
      exact (hAutv v).1 _ (Subgroup.mem_sup_left ⟨y, rfl⟩) x
    have hProper : ∀ v : Wm, ¬ (J = Jv v) →
        Integrable (fam.leviPairingIntegrand J (S lam v) g ψ)
          (normOneRationalQuotientHaarMeasure F (fam.M J)) ∧
        fam.leviPairing J (S lam v) g ψ = 0 := by
      intro v hv
      have hlt : Jv v < J := lt_of_le_of_ne (hJv_le v) (Ne.symm hv)
      exact (piece v).target.properPiece_pairing hlt rho hN Kinf (Pint lam v) (hPP v).2.2.1
        (hPP v).2.2.2.2 (fun u hu y => fam.pieceIntegral_radical_invariant (piece v)
          ((piece v).iwasawa K hK0').1 φ (hCTinv v) lam u hu y)
        Cabs dd hCabs0 hdd (hAbs v) ψ hψ B hBdecay g
    refine ⟨fun v => ?_, fun v hv => (hProper v hv).2, hS_full⟩
    by_cases hv : J = Jv v
    · rw [hS_full ⟨v, hv⟩]
      exact hdomFull ⟨v, hv⟩ g
    · exact (hProper v hv).1

/-- The convergent cuspidal Weyl expansion indexed once by each Weyl class
matching the source and target Levi simple roots. -/
def EisensteinCuspidalInducingWeylIndexedExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
        fam.IsCuspidalAlong I φ →
        ∀ J : StandardIndex F G fam.i fam.ν,
          ∃ (k : ℕ) (n : Fin k → normalizerPoints fam.i)
            (c : Fin k → (fam.M J ⟶ fam.M I)) (π : Fin k → (fam.P J ⟶ fam.M J)),
            (∃ e : Fin k ≃ fam.LeviMatchingWeylIndex I J,
              ∀ t, (e t).val = (QuotientGroup.mk (n t) : relativeWeylGroup fam.i)) ∧
            (∀ t, IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (n t).val (c t)) ∧
            (∀ t, fam.l J ≫ π t = 𝟙 (fam.M J)) ∧
            (∀ t, ∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk (n t)) α ∈
              positiveRelativeRoots fam.i fam.ν) ∧
            ∃ R : ℝ, ∀ lam, (fam.rootPresentation I).IsRegularParameter
                (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
                fam.maximalSplit.isSplitSubtorus.1 R lam →
              ∀ ψ, fam.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J ψ → ∀ g,
                fam.leviPairing J (fam.constantTerm J
                    ((fam.isIwasawaCompact_of_minimal hK I).eisensteinSeries φ lam)) g ψ =
                  ∑ t, fam.leviPairing J (fam.constantTerm J
                    ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
                      (fam.iU I) (fam.iU J ≫ fam.p J) (n t).val φ lam)) g ψ

set_option maxHeartbeats 1500000 in
/-- The proper source terms vanish by cuspidality. On each remaining term,
the source inclusion is the identity by cancellation of the parabolic
immersion. -/
theorem eisensteinCuspidalInducingWeylIndexedExpansion :
    EisensteinCuspidalInducingWeylIndexedExpansionStatement := by
  intro F _ _ G _ _ _ fam _ _ K hK hKmax hKlevi N d rho hsmooth hrho I φ hφ hcusp J
  classical
  obtain ⟨k, I', f, n, c, π, φ', hSource, hf, hW, hπ, hPos, _, hinj, hCovers, R, hR⟩ :=
    eisensteinCuspidalTestIndexedIntertwiningExpansion F G fam K hK hKmax hKlevi
      (N := N) (d := d) rho hsmooth hrho I φ hφ J
  let Good := {t : Fin k // I' t = I}
  let e := Fintype.equivFin Good
  let wClass (t : Good) : fam.LeviMatchingWeylIndex I J :=
    ⟨QuotientGroup.mk (n t.val), (hCovers _).2 ⟨t.val, t.property, rfl⟩⟩
  have hBij : Function.Bijective wClass := by
    constructor
    · intro s t h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro w
      obtain ⟨t, ht, h⟩ := (hCovers w.val).1 w.property
      exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  let eW := e.symm.trans (Equiv.ofBijective wClass hBij)
  let c₀ (t : Good) : fam.M J ⟶ fam.M I := t.property ▸ c t.val
  have hW₀ {I₀ : StandardIndex F G fam.i fam.ν} (hI₀ : I₀ = I)
      (w : normalizerPoints fam.i) (b : fam.M J ⟶ fam.M I₀)
      (hw : IsWeylConjugation (fam.p I₀) (fam.l I₀) (fam.p J) (fam.l J) w.val b) :
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w.val (hI₀ ▸ b) := by
    subst I₀
    exact hw
  refine ⟨Fintype.card Good, fun t => n (e.symm t).val, fun t => c₀ (e.symm t),
    fun t => π (e.symm t).val, ⟨eW, fun _ => rfl⟩,
    fun t => hW₀ (e.symm t).property _ _ (hW (e.symm t).val),
    fun t => hπ (e.symm t).val, fun t => hPos (e.symm t).val, R, ?_⟩
  intro lam hlam ψ hψ g
  let term (t : Fin k) := fam.leviPairing J (fam.constantTerm J
    ((fam.isIwasawaCompact_of_minimal hK (I' t)).intertwiningIntegral
      (fam.iU (I' t)) (fam.iU J ≫ fam.p J) (n t).val (φ' t) (parameterRestrict (f t) lam))) g ψ
  let full (t : Fin k) := fam.leviPairing J (fam.constantTerm J
    ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
      (fam.iU I) (fam.iU J ≫ fam.p J) (n t).val φ lam)) g ψ
  have hZero : ∑ t : {t : Fin k // I' t ≠ I}, term t.val = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hφt : φ' t.val = 0 :=
      (hSource t.val).2.trans (hcusp _ (lt_of_le_of_ne (hSource t.val).1 t.property))
    simp [term, hφt, IsIwasawaCompact.intertwiningIntegral, IsIwasawaCompact.intertwiningIntegrand,
      IsIwasawaCompact.parameterTwist, StandardParabolicFamily.constantTerm, subgroupConstantTerm,
      StandardParabolicFamily.leviPairing, StandardParabolicFamily.leviPairingIntegrand]
  have hSame {I₀ : StandardIndex F G fam.i fam.ν} (hI₀ : I₀ = I)
      (j₀ : fam.P I₀ ⟶ fam.P I) (hcomp : j₀ ≫ fam.p I = fam.p I₀)
      (φ₀ : AdelicGroupPoints F G → ℂ) (hφ₀ : φ₀ = fam.constantTerm I₀ φ)
      (w : normalizerPoints fam.i) :
      fam.leviPairing J (fam.constantTerm J
        ((fam.isIwasawaCompact_of_minimal hK I₀).intertwiningIntegral
          (fam.iU I₀) (fam.iU J ≫ fam.p J) w.val φ₀ (parameterRestrict j₀ lam))) g ψ =
        fam.leviPairing J (fam.constantTerm J
          ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
            (fam.iU I) (fam.iU J ≫ fam.p J) w.val φ lam)) g ψ := by
    subst I₀
    let : Mono (fam.p I).hom.hom := (fam.isCompatible I).parabolic.isClosedSubgroup.mono_overHom
    let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map
      (inferInstance : Mono (fam.p I).hom.hom)
    have hj₀ : j₀ = 𝟙 _ := (cancel_mono (fam.p I)).mp (by simpa only [Category.id_comp] using hcomp)
    rw [hj₀, parameterRestrict_id, LinearMap.id_apply, hφ₀,
      fam.constantTerm_eq_self_of_automorphicOn I hφ]
  calc
    _ = ∑ t, term t := hR lam hlam ψ hψ g
    _ = ∑ t : Good, term t.val := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun t : Fin k => I' t = I) term, hZero, add_zero]
    _ = ∑ t : Good, full t.val := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact hSame t.property (f t.val) (hf t.val) (φ' t.val) (hSource t.val).2 (n t.val)
    _ = ∑ t : Fin (Fintype.card Good), full (e.symm t).val :=
      (Equiv.sum_comp e.symm (fun t : Good => full t.val)).symm

end Langlands.Global
