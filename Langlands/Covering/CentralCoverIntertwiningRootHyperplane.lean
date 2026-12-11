import Langlands.Covering.CentralCoverIntertwiningInvertedRootExpansion
import Langlands.Covering.CentralCoverIntertwiningCompactTransport
import Langlands.Covering.CentralCoverIntertwiningConjugateTarget
import Langlands.Covering.CentralCoverRootHyperplaneReduction
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions

universe u v

section Embedding

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  {E : Type v} [Group E] [TopologicalSpace E] (π : E →* AdelicGroupPoints F G)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- A positive-size closed representation can be used for the growth bound
in a covering automorphic space. In size zero the adelic group is trivial
and the original growth bound is uniform. -/
theorem exists_positiveMatrixEmbedding_transfer_coverAutomorphy (hrho : IsClosedSubgroup rho) :
    ∃ (N' : ℕ) (rho' : MatrixRepresentation G (Fin N')), 0 < N' ∧ IsClosedSubgroup rho' ∧
      ∀ (Γ : Subgroup E) (H : Subgroup (InfiniteAdelicGroupPoints F G)) (f : E → ℂ),
        IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ H rho f →
        IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ H rho' f := by
  rcases Nat.eq_zero_or_pos N with hZero | hN
  · subst hZero
    obtain ⟨N', rho', hN', hrho', _⟩ :=
      exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero' rho hrho
    refine ⟨N', rho', hN', hrho', fun Γ H f hf => ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩⟩
    obtain ⟨C, hC, e, hCbound⟩ := hf.2.2.2.2
    let B := C * Langlands.Global.RepresentationGrowth.adelicSourceNorm F G rho 1 ^ e
    refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), 0, fun g => ?_⟩
    rw [Real.rpow_zero, mul_one]
    have hg := hCbound g
    rw [hsub.elim (π g) 1] at hg
    exact hg.trans (le_max_left _ _)
  · exact ⟨N, rho, hN, hrho, fun _ _ _ hf => hf⟩

end Embedding

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 24000000 in
/-- Transport the inverted-root factorization through a standard model of
the source, a rational conjugation of the target and a finite change of compact. -/
theorem coverIntertwiningRootHyperplaneContinuation :
    CoverIntertwiningRootHyperplaneContinuationStatement.{u, v} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ instW _ hA hT q _ iV l' _ proj w c
    hG hU hq hV hl' hmul hproj hw E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hQ N d rho hsmooth hcalc φ hKmax hrho hφ
  classical
  obtain ⟨N', rho', hN', hrho', hTransfer⟩ :=
    exists_positiveMatrixEmbedding_transfer_coverAutomorphy rho π hsmooth hcalc hrho
  have hφ' := hTransfer _ _ _ hφ
  let fam := r.standardFamily hG
  let I := r.standardIndex hG
  let rI := fam.rootPresentation I
  let hAI := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hTstd := fam.maximalSplit.isSplitSubtorus.1
  let Wstd : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _
    (hG.finite_relativeWeylGroup _ fam.maximalSplit)
  let : Fintype (relativeWeylGroup fam.i) := Wstd
  have hWstd : Wstd = instW := Subsingleton.elim _ _
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
    fun J => (fam.rootPresentation J).mono_groupHom_f
  obtain ⟨j⟩ := nonempty_coverStandardRadicalLifts fam hπ hσ
  let lift := j.representedRadicalLift
  have hlift := j.isLift_representedRadicalLift
  have hpI : IsClosedSubgroup (fam.p I) := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hp : IsClosedSubgroup p := r.isCompatible.parabolic.isClosedSubgroup
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  let eP := hpI.sourceIsoOfRangeEq hp hpRange
  have heP : eP.hom ≫ p = fam.p I := hpI.sourceIsoOfRangeEq_hom_comp hp hpRange
  have hUR : SubgroupFunctor.range (iU ≫ p) = SubgroupFunctor.range (fam.iU I ≫ fam.p I) :=
    range_comp_unipotentRadical_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1
  have hMI : IsClosedSubgroup (fam.l I ≫ fam.p I) := (fam.isCompatible I).levi.isClosedSubgroup.comp hpI
  have hM : IsClosedSubgroup (l ≫ p) := r.isCompatible.levi.isClosedSubgroup.comp hp
  have hMR : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  let eM := hMI.sourceIsoOfRangeEq hM hMR
  have heM : eM.hom ≫ l = fam.l I ≫ eP.hom := by
    let : Mono p.hom.hom.left := hp.mono
    have hpOver : Mono p.hom.hom := Over.mono_of_mono_left _
    let : Mono p := (Grp.forget _).mono_of_mono_map (f := p) hpOver
    apply (cancel_mono p).mp
    rw [Category.assoc, Category.assoc, heP]
    exact hMI.sourceIsoOfRangeEq_hom_comp hM hMR
  let : LocallyOfFiniteType (fam.U I).X.hom :=
    (show IsClosedSubgroup (fam.iU I ≫ fam.p I) from fam.closedU I).locallyOfFiniteType
  have hSub : parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (lift I) ≤
      parabolicCoverSubgroup σ iU l jU := by
    have hle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I)) ≤
        parabolicUnipotentImage F p iU := by rw [← hUR]; exact le_rfl
    have heq := unipotentLift_eq_of_le hπ (fam.iU I ≫ fam.p I) (fam.isUnipotentRadical I).1.isUnipotent
      hle (hlift I).lift hjU.lift
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      change j.representedRadicalLift I x ∈ _
      rw [heq]
      exact Subgroup.mem_sup_left ⟨_, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change x.val ∈ rationalImage F (fam.l I ≫ fam.p I) at hx
      rw [rationalImage_eq_of_range_eq _ _ hMR] at hx
      exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  obtain ⟨J, s, eQ, eL, heQ, heL, hVR⟩ := fam.exists_standardConjugate q iV l' hq hV hl'
  let q' := q ≫ (G.innerIso s).hom
  have hq' : IsParabolicSubgroup q' := hq.comp_iso (G.innerIso s)
  let : IsClosedImmersion q'.hom.hom.left := hq'.isClosedSubgroup
  let : IsClosedImmersion (iV ≫ q').hom.hom.left := by
    have h : IsClosedImmersion ((iV ≫ q) ≫ (G.innerIso s).hom).hom.hom.left :=
      IsClosedSubgroup.comp_iso (i := iV ≫ q) (inferInstance : IsClosedImmersion (iV ≫ q).hom.hom.left) _
    simpa only [q', Category.assoc] using h
  obtain ⟨jV', hjV'⟩ := (hπ.existsUnique_parabolicUnipotentLift hσ hq' hV).exists
  obtain ⟨hw', hQ', -, hConj⟩ := coverIntertwiningConjugateTarget F G P M U Q M' V
    p iU l q iV l' proj w s c hw hU hV.1.isUnipotent E π σ jU jV jV' hπ hσ hjU hjV hjV'
    K hK hQ φ (fun n g => hφ.1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) g)
  let b := σ (rationalInnerPoint F G s)
  have hQR : SubgroupFunctor.range (fam.p J) = SubgroupFunctor.range q' :=
    le_antisymm (SubgroupFunctor.range_le_of_factor eQ.hom heQ)
      (SubgroupFunctor.range_le_of_factor eQ.inv (by rw [← heQ, Iso.inv_hom_id_assoc]))
  let B : StandardIndex F G fam.i fam.ν := ⟨∅, empty_subset _⟩
  obtain ⟨K₀, hK₀, hInf⟩ := iwasawaWithInfiniteCompact F G (fam.P B) (fam.p B) hG
    (fam.isCompatible B).parabolic (K.comap (ofInfinite F G).toMonoidHom) hKmax.isMaximalCompact_comap_ofInfinite
  let hKs := fam.isIwasawaCompact_of_minimal hK₀.isIwasawaCompact
  have hK₀max := hK₀.1
  have hInf' : K.map (infinite F G).toMonoidHom = K₀.map (infinite F G).toMonoidHom := by
    rw [← hKmax.comap_ofInfinite_eq_map_infinite, ← hK₀max.comap_ofInfinite_eq_map_infinite, hInf]
  let hK₀p := (hKs I).of_range_eq hpRange
  let hK₀q := (hKs J).of_range_eq hQR
  obtain ⟨m, cut, coeff, ind, hcut, hEntire, R, hCompact⟩ :=
    coverIntertwiningCompactTransport r hA hT (l' := l') proj (s * w) c π σ jU jV' hK hQ'
      hK₀p hK₀q rho' hsmooth hcalc hG hU hq' hV hmul hw' hπ hσ hjU hjV'
      hKmax hK₀max hInf' hN' hrho' φ hφ'
  let c₀ : fam.M J ⟶ fam.M I := eL.hom ≫ c ≫ eM.inv
  let proj₀ : fam.P J ⟶ fam.M J := eQ.hom ≫ proj ≫ eL.inv
  let iota : ComplexCharacterParameter F P ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P I) :=
    parameterRestrictIsoEquiv eP
  have hw₀ : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (s * w) c₀ := by
    have : IsIso c := hw.isIso
    refine ⟨inferInstanceAs (IsIso (eL.hom ≫ c ≫ eM.inv)), ?_⟩
    have h1 : eM.inv ≫ fam.l I ≫ fam.p I = l ≫ p := by
      rw [← heP, ← Category.assoc (fam.l I), ← heM, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [c₀, Category.assoc, h1, hw'.comp_eq]
    rw [← Category.assoc eL.hom, heL, Category.assoc, reassoc_of% heQ]
  have hproj₀ : fam.l J ≫ proj₀ = 𝟙 (fam.M J) := by
    simp only [proj₀, ← Category.assoc, ← heL]
    simp only [Category.assoc, reassoc_of% hproj, Iso.hom_inv_id]
  have hW : proj₀ ≫ c₀ ≫ fam.l I ≫ eP.hom = eQ.hom ≫ proj ≫ c ≫ l := by
    simp only [proj₀, c₀, Category.assoc, Iso.inv_hom_id_assoc, ← heM]
  obtain ⟨y, eT, heT⟩ := weylTorusAlignment F G (fam.P I) (fam.M I) (fam.P J) (fam.M J) (fam.A I)
    (fam.A J) (fam.p I) (fam.l I) (fam.a I) rI (fam.p J) (fam.l J) (fam.a J)
    (fam.rootPresentation J) (s * w) c₀ hw₀
  let n₀ := (s * w) * (y ≫ (fam.l I ≫ fam.p I).hom.hom)
  have hn₀inv : n₀⁻¹ ∈ normalizerPoints fam.i := by
    refine ⟨CommGroupScheme.isoOfGroupIso eT, ?_⟩
    change fam.i ≫ (G.innerIso n₀⁻¹).hom = eT.hom ≫ fam.i
    rwa [innerIso_inv_hom]
  let n : normalizerPoints fam.i := ⟨n₀, (normalizerPoints fam.i).inv_mem_iff.mp hn₀inv⟩
  let c₁ := c₀ ≫ ((fam.M I).innerIso y).inv
  have hw₁ : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c₁ := hw₀.mul_right_levi y
  have hcut₀ (t : Fin m) : IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (lift I)) (K₀.comap (ofInfinite F G).toMonoidHom) rho' (cut t) :=
    ⟨fun x hx => (hcut t).1 x (hSub hx), (hcut t).2⟩
  let Op (t : Fin m) (lam : ComplexCharacterParameter F (fam.P I)) (g : E) :=
    intertwiningOperator (hKs I) (hKs J) π σ (fam.iU I) (fam.l I) (fam.iU J) (lift J) c₁ proj₀ n.val (cut t) lam g
  have hOp (t : Fin m) :=
    coverIntertwiningInvertedRootExpansion fam hKs π σ lift rho' hsmooth hcalc hπ hσ hlift
      hK₀max hN' hrho' I J n c₁ proj₀ hw₁ hproj₀ (cut t) (hcut₀ t)
  have hOpEq (t : Fin m) (lam : ComplexCharacterParameter F P) (g : E) :
      intertwiningOperator hK₀p hK₀q π σ iU l iV jV' c proj (s * w) (cut t) lam g = Op t (iota lam) g := by
    have hStd :
        intertwiningOperator hK₀p hK₀q π σ iU l iV jV' c proj (s * w) (cut t) lam g =
          intertwiningOperator (hKs I) (hKs J) π σ (fam.iU I) (fam.l I) (fam.iU J) (lift J)
            c₀ proj₀ (s * w) (cut t) (iota lam) g := by
      have hWpar := weylParameter_parameterRestrict_eq l c proj (fam.l I) c₀ proj₀ eP.hom eQ.hom hW lam
      have hfQ : eQ.hom ≫ q' = fam.p J := heQ
      have hVR' : SubgroupFunctor.range (iV ≫ q') = SubgroupFunctor.range (fam.iU J ≫ fam.p J) := hVR
      let : LocallyOfFiniteType V.X.hom := by let := hV.1.smooth; infer_instance
      have hle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q')) ≤
          parabolicUnipotentImage F (fam.p J) (fam.iU J) := by rw [hVR']; exact le_rfl
      have hEq := unipotentLift_eq_of_le hπ (iV ≫ q') hV.1.isUnipotent hle
        (isUnipotentLift_coverRepresentedRadicalLift iV jV' hjV').lift (hlift J).lift
      have hcompat (x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q')))
          (y : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
          (hxy : x.val = y.val) :
          coverRepresentedRadicalLift iV jV' x = coverRepresentedRadicalLift (fam.iU J) (lift J) y := by
        rw [hEq]
        exact congrArg (lift J) (Subtype.ext hxy)
      have hint := coverIntertwiningIntegralRangeTransport hK₀p (hKs I) π σ iU (fam.iU I)
        (iV ≫ q') (fam.iU J ≫ fam.p J) (coverRepresentedRadicalLift iV jV')
        (coverRepresentedRadicalLift (fam.iU J) (lift J)) (s * w) hUR hVR' hcompat (cut t) lam (iota lam)
        (by rw [show iota lam = parameterRestrict eP.hom lam from rfl]
            exact coverParameterTwist_restrict_of_comp_eq hK₀p (hKs I) π eP.hom heP (cut t) lam)
      unfold intertwiningOperator
      rw [show iota lam = parameterRestrict eP.hom lam from rfl, hWpar,
        ← map_neg (parameterRestrict eQ.hom),
        hK₀q.heightPower_restrict_of_comp_eq (hKs J) eQ.hom hfQ]
      exact congrArg (fun z => hK₀q.heightPower (-weylParameter l c proj lam) (π g) * z) (congrFun hint g)
    exact hStd.trans (coverIntertwiningOperator_eq_of_eq_mul_levi fam hKs lift rfl hw₀ hw₁
      hproj₀ hproj₀ y rfl hσ (hlift I) (hcut₀ t).1 (iota lam) g)
  let wp := weylParameter l c proj
  let entire (t : Fin m) (lam) := hQ'.heightPower (wp lam) (π b) * coeff t lam
  have hEnt (t : Fin m) : IsEntireInCoordinates (entire t) := by
    refine IsEntireInCoordinates.mul ?_ (hEntire t)
    intro rank e
    let form := ((complexParameterPairing F Q).flip (hQ'.height (π b))).comp (wp.comp e.toLinearMap)
    exact form.toContinuousLinearMap.differentiable.cexp
  have hReg (R' : ℝ) : ∃ R'' : ℝ, ∀ lam, r.IsRegularParameter hA hT R'' lam →
      rI.IsRegularParameter hAI hTstd R' (iota lam) := by
    refine ⟨R', fun lam hlam => ?_⟩
    have hreg := (eisensteinRegularityParabolicTransport F G P M (fam.P I) (fam.M I) r.data.T A (fam.A I)
      r.data.i r.data.ν r.data.J r.data.f (fam.f I) p l a (fam.p I) (fam.l I) (fam.a I)
      r.isCompatible (fam.isCompatible I) hA hAI hT hG eP.hom heP R' lam).mpr hlam
    change @ParabolicRootPresentation.IsRegularParameter F _ _ _ G _ _ _ _ _ rI _ Wstd _
      hAI hTstd R' (parameterRestrict eP.hom lam)
    rw [hWstd]
    exact hreg
  have hRoot (β₀) (hβ₀ : β₀ ∈ fam.invertedRoots I n) :
      ∃ β ∈ r.unipotentRoots, ∀ nu, r.rootFunctional hA hT β nu = 0 →
        rI.rootFunctional hAI hTstd β₀ (iota nu) = 0 := by
    obtain ⟨hβ, χ, hχ, rfl⟩ := hβ₀.1
    refine ⟨r.data.f ≫ χ, ⟨fun h0 => hβ ((rI.restrict_positiveRoot_eq_zero_iff hχ).mpr
      ((r.restrict_positiveRoot_eq_zero_iff hχ).mp h0)), χ, hχ, rfl⟩, fun nu hnu => ?_⟩
    have hroot := (rootFunctional_parameterRestrict_eq_of_comp_eq r.isCompatible (fam.isCompatible I) hA
      hAI hT hG eP.hom heP χ nu).trans hnu
    change (@ParabolicRootPresentation.rootFunctional F _ G _ _ _ _ _ _ _ rI _ Wstd _
      hAI hTstd (fam.f I ≫ χ)) (parameterRestrict eP.hom nu) = 0
    rw [hWstd]
    exact hroot
  have hCombined : ∃ R' : ℝ, ∀ lam, r.IsRegularParameter hA hT R' lam → ∀ g,
      intertwiningOperator hK hQ π σ iU l iV jV c proj w φ lam g =
        ∑ t, entire t lam * ind t (b * g) * Op t (iota lam) (b * g) := by
    refine ⟨R, fun lam hlam g => ?_⟩
    have h1 : intertwiningOperator hK hQ π σ iU l iV jV c proj w φ lam g =
        hQ'.heightPower (wp lam) (π b) *
          intertwiningOperator hK hQ' π σ iU l iV jV' c proj (s * w) φ lam (b * g) := by
      rw [hConj lam g, ← mul_assoc, mul_comm (hQ'.heightPower (wp lam) (π b)),
        hQ'.heightPower_neg_mul, one_mul]
    rw [h1, hCompact lam hlam (b * g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hOpEq]
    simp only [entire, mul_assoc]
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := by
    have := (r.rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  obtain ⟨k, ψ, co, D, hmer, hag, K₁, n₁, fac, hfac, heq⟩ :=
    exists_rootFactorization_of_combination (L := r.rootFunctional hA hT) (R := r.unipotentRoots)
      (RegX := r.IsRegularParameter hA hT) (fun hle h α hα => hle.trans_lt (h α hα))
      iota hReg hRoot entire hEnt (fun t g => ind t (b * g)) (fun _ g => b * g) Op hOp _ hCombined
  refine ⟨k, ψ, co, D, hmer, hag, fun rank e s₀ => ?_⟩
  have hPoles (i : Fin k) : HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots (co i) D :=
    (HasRootHyperplanePoles.finset_sum Finset.univ fun s _ =>
      HasRootHyperplanePoles.finset_prod Finset.univ fun t _ => (hfac i s t).hasRootHyperplanePoles).congr
        fun x hx => (heq i x hx).symm
  exact exists_rootPoleData_sum_mul hPoles ψ rank e s₀

/-- The first assertion of Bernstein and Lapid Theorem 2.3(6) on a finite
central covering. -/
theorem coverIntertwiningRootHyperplane : CoverIntertwiningRootHyperplaneStatement.{u, v} :=
  coverIntertwiningRootHyperplane_of_continuation coverIntertwiningRootHyperplaneContinuation

end Langlands.Covering.CentralCover
