import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalClassBijectionStatement
import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalDensityProof
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalAlgebraicDecompositionProof
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalFiniteVectorComparisonProof
import Langlands.Automorphic.GroupSchemePositiveCuspidalFormMemLpProof
import Langlands.Global.AdelicL2CuspidalAlgebraicRealizationProof

/-! # Classical and unitary cuspidal isomorphism classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.FiniteVectors Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  PositiveRealTorus

/-- Every classical cuspidal form descending to the canonical split-centre quotient is
bounded and square integrable. The continuous and measure comparisons identify its
pullback with the same cuspidal form on the positive rational quotient. -/
private theorem canonicalClassicalCuspidalBoundedMemLp
    (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    (hKinf : Langlands.CompactIwasawa.IsMaximalCompact Kinf)
    (f : C(CanonicalQuotient F G, ℂ))
    (hf : f ∈ quotientCuspidalFormSubrepresentation F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G) Kinf rho hsmooth hcalc hPD hG hrho hKinf hN) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B) ∧ MemLp f 2 (canonicalMeasure F G) := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let h := canonicalSubgroup_eq_imageSubgroup F G
  let g := (continuousQuotientEquiv F G h).symm f
  have heq : continuousQuotientEquiv F G h g = f :=
    (continuousQuotientEquiv F G h).apply_symm_apply f
  have hpull := quotientContinuousPullback_continuousQuotientEquiv F G h g
  rw [heq] at hpull
  obtain ⟨φ, hφ⟩ := (mem_quotientCuspidalFormSubrepresentation F G
    (canonicalRestrictionTorus F G) (canonicalRestrictionComponent F G)
    Kinf rho hsmooth hcalc hPD hG hrho hKinf hN f).mp hf
  have hg : g ∈ positiveCuspidalFormSubrepresentation F G Kinf rho hsmooth hcalc
      hPD hG hrho hKinf hN T i :=
    (mem_positiveCuspidalFormSubrepresentation F G Kinf rho hsmooth hcalc
      hPD hG hrho hKinf hN T i g).mpr ⟨φ, hφ.trans hpull⟩
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  obtain ⟨J, _, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent F G).1.1.1
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨⟨B, hB, hbound⟩, hLp⟩ :=
    groupSchemePositiveCuspidalFormMemLp F G hPD hG hsmooth hcalc rho hrho hN Kinf hKinf
      T i (canonical_characterRestrict_injective F G centralSplitTorusCharacter hG)
      J e (isSplitComponent_canonicalComponent F G).1.2 g hg
  rw [← heq]
  exact ⟨⟨B, hB, fun x => hbound ((quotientHomeomorph F G h).symm x)⟩,
    (memLp_continuousQuotientEquiv_iff F G h g).mpr hLp⟩

/-- Taking finite vectors and taking the Hilbert closure identify the classical
and unitary cuspidal occurrences and their isomorphism classes. -/
theorem groupSchemeCanonicalClassicalCuspidalClassBijection :
    GroupSchemeCanonicalClassicalCuspidalClassBijectionStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  intro E R Kinf π I S Fn hcalc C IsStable IsAlgebraicOccurrence IsHilbertOccurrence
    AlgebraicallyIsomorphic
  let : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let SM := Langlands.Archimedean.smoothVectors I π
  let hKinf := hK.isMaximalCompact_comap_ofInfinite
  refine ⟨canonicalClassicalCuspidalBoundedMemLp F G hPD hG rho hN hrho hsmooth hcalc Kinf hKinf,
    ?_⟩
  have hSClosed : IsClosed (S : Set E) :=
    isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let : CompleteSpace S := hSClosed.completeSpace_coe
  have hCS : C ≤ S :=
    C.le_topologicalClosure.trans_eq
      (groupSchemeCanonicalClassicalCuspidalDensity F G hPD hG Kinf hKinf rho hN hrho hsmooth)
  have hCompare (V : Submodule ℂ E) (hV : IsHilbertOccurrence V) (x : E) (hx : x ∈ V) :
      x ∈ C ↔ x ∈ Fn := by
    let family : Unit → Submodule ℂ E := fun _ => V
    have hOrtho : OrthogonalFamily ℂ (fun j => ↥(family j)) (fun j => (family j).subtypeₗᵢ) :=
      OrthogonalFamily.of_pairwise fun _ _ h => (h (Subsingleton.elim _ _)).elim
    exact (groupSchemeCanonicalCuspidalFiniteVectorComparison F G hPD hG K hK
      rho hN hrho hsmooth hcalc Unit family (fun _ => hV.1) (fun _ => hV.2)
      hOrtho x (le_iSup family () hx)).trans (mem_canonicalL2FiniteSubmodule hG K x).symm
  have hFiniteSmooth (V : Submodule ℂ E) (hV : IsIrreducibleSubrepresentation ρ V) :
      V ⊓ Fn ≤ SM := fun x hx =>
    adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK V hV x hx.1
      ((mem_canonicalL2FiniteSubmodule hG K x).mp hx.2)
  have hFiniteStable (V : Submodule ℂ E) (hV : IsIrreducibleSubrepresentation ρ V) :
      IsStable (V ⊓ Fn) := by
    obtain ⟨_, _, _, hCompact, hFinite, hEnv⟩ :=
      adelicL2FiniteVectorRealization F G hG K hK rho hrho hsmooth V hV
    refine ⟨?_, ?_, ?_⟩
    · intro k x hx
      obtain ⟨y, hy, _⟩ := hCompact k ⟨x, hx⟩
      rw [← hy]
      exact y.property
    · intro l x hx
      obtain ⟨y, hy, _⟩ := hFinite l ⟨x, hx⟩
      rw [← hy]
      exact y.property
    · intro X x hx
      obtain ⟨w, hw, y, hy, _⟩ :=
        hEnv (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) ⟨x, hx⟩
      have hlie := SmoothVectorEnveloping.envelopingAction_ι_tmul (π := π) hcalc (1 : ℂ) X w
      rw [one_smul, hw] at hlie
      rw [← hlie, ← hy]
      exact y.property
  obtain ⟨A, hA, hOrthogonal, hTotal, _⟩ := canonicalFullAEL2CuspidalDiscreteDecomposition F G hPD hG
  have hOccurrence (a : A) : IsHilbertOccurrence a.val := by
    obtain ⟨hSub, hNe, hClosed, hInv, hIrred⟩ := hA a.val a.property
    exact ⟨⟨hClosed, hNe, hInv, hIrred⟩, hSub⟩
  let P (a : A) : Submodule ℂ S := a.val.comap S.subtype
  have hClosed (a : A) : IsClosed (P a : Set S) :=
    (hOccurrence a).1.1.preimage continuous_subtype_val
  let (a : A) : CompleteSpace (P a) := (hClosed a).completeSpace_coe
  have hFamily : OrthogonalFamily ℂ (fun a => ↥(P a)) (fun a => (P a).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro a b hab
    exact Submodule.IsOrtho.comap (𝕜 := ℂ) S.subtypeₗᵢ
      (hOrthogonal a.property b.property (fun e => hab (Subtype.ext e)))
  have hMap : (⨆ a, P a).map S.subtype = sSup A := by
    rw [Submodule.map_iSup, sSup_eq_iSup']
    exact iSup_congr fun a =>
      (Submodule.map_comap_subtype S a.val).trans (inf_eq_right.mpr (hOccurrence a).2)
  have hSum : IsHilbertSum ℂ (fun a => ↥(P a)) (fun a => (P a).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal P hFamily (by
      intro v _
      change v ∈ closure (↑(⨆ a, P a) : Set S)
      rw [closure_subtype]
      change (v : E) ∈ ((⨆ a, P a).map S.subtype).topologicalClosure
      rw [hMap, hTotal]
      exact v.property)
  have hPInvariant (a : A) (g : AdelicGroupPoints F G) (v : S) (hv : v ∈ P a) :
      (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter hPD hG
        ).toRepresentation g v ∈ P a :=
    (hOccurrence a).1.2.2.1 g v.val hv
  obtain ⟨hProjection, hDecompose, _⟩ :=
    groupSchemeCanonicalCuspidalAlgebraicDecomposition F G hPD hG K hK rho hN hrho
      hsmooth hcalc A P hSum hPInvariant
  have hSummands (x : E) (hx : x ∈ C) :
      ∃ (s : Finset A) (v : A → E),
        (∀ a, v a ∈ a.val ⊓ Fn) ∧ (∑ a ∈ s, v a) = x := by
    let z : S := ⟨x, hCS hx⟩
    let v (a : A) : E := (P a).starProjection z
    obtain ⟨s, hs⟩ := hDecompose z hx
    refine ⟨s, v, fun a => ?_, ?_⟩
    · have hV : v a ∈ a.val := (P a).starProjection_apply_mem z
      exact ⟨hV, (hCompare a.val (hOccurrence a) _ hV).mp (hProjection a z hx)⟩
    · have h := congrArg S.subtype hs
      rw [map_sum] at h
      exact h
  have hCContains (V : Submodule ℂ E) (hV : IsHilbertOccurrence V) : V ⊓ Fn ≤ C :=
    fun x hx => (hCompare V hV x hx.1).mpr hx.2
  have hCFull : C ≤ S ⊓ Fn ⊓ SM := by
    intro x hx
    obtain ⟨s, v, hv, hSumV⟩ := hSummands x hx
    rw [← hSumV]
    exact Submodule.sum_mem _ fun a _ =>
      ⟨⟨(hOccurrence a).2 (hv a).1, (hv a).2⟩, hFiniteSmooth a.val (hOccurrence a).1 (hv a)⟩
  refine ⟨hCFull, ?_, ?_, ?_, ?_⟩
  · have hLinear (B : E →ₗ[ℂ] E)
        (hB : ∀ a : A, ∀ x ∈ a.val ⊓ Fn, B x ∈ a.val ⊓ Fn) :
        ∀ x ∈ C, B x ∈ C := by
      intro x hx
      obtain ⟨s, v, hv, hSumV⟩ := hSummands x hx
      rw [← hSumV, map_sum]
      exact Submodule.sum_mem _ fun a _ => hCContains a.val (hOccurrence a) (hB a _ (hv a))
    refine ⟨fun k => hLinear (R (ofInfinite F G k.val)).toLinearMap
      (fun a => (hFiniteStable a.val (hOccurrence a).1).1 k),
      fun l => hLinear (R (ofFinite F G l)).toLinearMap
        (fun a => (hFiniteStable a.val (hOccurrence a).1).2.1 l), ?_⟩
    intro X x hx
    obtain ⟨s, v, hv, hSumV⟩ := hSummands x hx
    let w (a : A) : SM := ⟨v a, hFiniteSmooth a.val (hOccurrence a).1 (hv a)⟩
    have hw : (∑ a ∈ s, w a) = (⟨x, (hCFull hx).2⟩ : SM) := by
      apply SM.subtype_injective
      rw [map_sum]
      exact hSumV
    let D := SM.subtype.comp (smoothLieDerivative I π X)
    change D ⟨x, (hCFull hx).2⟩ ∈ C
    rw [← hw, map_sum]
    exact Submodule.sum_mem _ fun a _ => hCContains a.val (hOccurrence a)
      ((hFiniteStable a.val (hOccurrence a).1).2.2 X _ (hv a))
  · intro V hV
    have hClose : (V ⊓ Fn).topologicalClosure = V := by
      apply le_antisymm
        (Submodule.topologicalClosure_minimal _ inf_le_left hV.1.1)
      have hDense := subset_closure_canonicalL2FiniteVectors hG hK.1 hV.1.1 hV.1.2.2.1
      intro x hx
      change x ∈ closure (↑(V ⊓ Fn) : Set E)
      have hSet : (↑(V ⊓ Fn) : Set E) = {y | y ∈ V ∧ IsCanonicalL2FiniteVector hG K y} :=
        Set.ext fun y => and_congr_right fun _ => mem_canonicalL2FiniteSubmodule hG K y
      rw [hSet]
      exact hDense hx
    have hNonzero : V ⊓ Fn ≠ ⊥ := by
      intro hBot
      apply hV.1.2.1
      rw [← hClose, hBot, isClosed_singleton.submodule_topologicalClosure_eq
        (s := (⊥ : Submodule ℂ E))]
    refine ⟨⟨hCContains V hV, hFiniteStable V hV.1, hNonzero, ?_⟩, hClose⟩
    intro M hM hStable
    exact adelicL2CuspidalAlgebraicIrreducibility F G hPD hG K hK rho hN hrho hsmooth
      V hV.1 hV.2 M hM hStable.1 hStable.2.1 hStable.2.2
  · intro M hM
    obtain ⟨hIrred, hRecover⟩ := adelicL2CuspidalAlgebraicRealization F G hPD hG K hK rho
      hN hrho hsmooth M (hM.1.trans hCFull) hM.2.1 hM.2.2.1 hM.2.2.2
    exact ⟨⟨hIrred, Submodule.topologicalClosure_minimal _ (hM.1.trans hCS) hSClosed⟩, hRecover⟩
  · intro V W hV hW
    constructor
    · rintro ⟨U, hU⟩
      let : CompleteSpace V := hV.1.1.completeSpace_coe
      let : CompleteSpace W := hW.1.1.completeSpace_coe
      have hLift (Y Z : Submodule ℂ E) [Y.HasOrthogonalProjection]
          (hY : ∀ a, ∀ x ∈ Y, R a x ∈ Y) (J : Y ≃ₗᵢ[ℂ] Z)
          (hJ : ∀ a (x : Y), (J ⟨R a x, hY a x x.2⟩ : E) = R a (J x)) :
          ∃ B : E →L[ℂ] E, (∀ a x, B (R a x) = R a (B x)) ∧
            ∀ x : Y, B x = (J x : E) := by
        let B := Z.subtypeL ∘L J.toLinearIsometry.toContinuousLinearMap ∘L Y.orthogonalProjectionOnto
        refine ⟨B, ?_, fun x => ?_⟩
        · intro a x
          have hProj := Langlands.TraceFormula.IsotypicTrace.starProjection_commute
            R (inner_canonicalL2RightAction hG) Y a (hY a) (hY a⁻¹) x
          have hOnto : Y.orthogonalProjectionOnto (R a x) =
              ⟨R a (Y.orthogonalProjectionOnto x), hY a _ (Y.orthogonalProjectionOnto x).2⟩ :=
            Subtype.ext hProj
          change (J (Y.orthogonalProjectionOnto (R a x)) : E) =
            R a (J (Y.orthogonalProjectionOnto x))
          rw [hOnto]
          exact hJ a _
        · change (J (Y.orthogonalProjectionOnto x) : E) = (J x : E)
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      let ρK : Representation ℂ Kinf E :=
        (ρ.comp (ofInfinite F G).toMonoidHom).comp Kinf.subtype
      have hMapsFinite (B : E →L[ℂ] E) (hB : ∀ a x, B (R a x) = R a (B x)) :
          ∀ x ∈ Fn, B x ∈ Fn := by
        let BK : ρK.IntertwiningMap ρK :=
          { toLinearMap := B.toLinearMap
            isIntertwining' := fun k => by ext1 x; exact hB (ofInfinite F G k.val) x }
        intro x hx
        obtain ⟨hCompact, L, hOpen, hFix⟩ := (mem_canonicalL2FiniteSubmodule hG K x).mp hx
        have hCompact' : IsFiniteVector ρK x := hCompact
        exact (mem_canonicalL2FiniteSubmodule hG K (B x)).mpr
          ⟨hCompact'.map BK, L, hOpen, fun l hl => (hB _ _).symm.trans (congrArg B (hFix l hl))⟩
      obtain ⟨B, hB, hBOnV⟩ := hLift V W hV.1.2.2.1 U hU
      have hSymm : ∀ a (y : W), (U.symm ⟨R a y, hW.1.2.2.1 a y y.2⟩ : E) =
          R a (U.symm y) := by
        intro a y
        have h : U ⟨R a (U.symm y), hV.1.2.2.1 a _ (U.symm y).2⟩ =
            (⟨R a y, hW.1.2.2.1 a y y.2⟩ : W) :=
          Subtype.ext (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hU a (U.symm y))
        rw [← h, LinearIsometryEquiv.symm_apply_apply]
      obtain ⟨B', hB', hBOnW⟩ := hLift W V hW.1.2.2.1 U.symm hSymm
      let T : ↥(V ⊓ Fn) ≃ₗ[ℂ] ↥(W ⊓ Fn) :=
        { toFun := fun x => ⟨B x, ⟨by rw [hBOnV ⟨x, x.2.1⟩]; exact (U ⟨x, x.2.1⟩).2,
            hMapsFinite B hB _ x.2.2⟩⟩
          invFun := fun y => ⟨B' y, ⟨by rw [hBOnW ⟨y, y.2.1⟩]; exact (U.symm ⟨y, y.2.1⟩).2,
            hMapsFinite B' hB' _ y.2.2⟩⟩
          left_inv := fun x => by
            apply Subtype.ext
            change B' (B x) = (x : E)
            rw [hBOnV ⟨x, x.2.1⟩, hBOnW (U ⟨x, x.2.1⟩), LinearIsometryEquiv.symm_apply_apply]
          right_inv := fun y => by
            apply Subtype.ext
            change B (B' y) = (y : E)
            rw [hBOnW ⟨y, y.2.1⟩, hBOnV (U.symm ⟨y, y.2.1⟩), LinearIsometryEquiv.apply_symm_apply]
          map_add' := fun x y => Subtype.ext (B.map_add x y)
          map_smul' := fun c x => Subtype.ext (B.map_smul c x) }
      refine ⟨T, fun k x x' hx => ?_, fun l x x' hx => ?_, fun X x x' hx => ?_⟩
      · change B (x' : E) = R (ofInfinite F G k.val) (B x)
        rw [hx, hB]
      · change B (x' : E) = R (ofFinite F G l) (B x)
        rw [hx, hB]
      · change B (x' : E) = lieDerivative I π X (B x)
        rw [hx]
        exact (SmoothIntertwiner.lieDerivative_map I π π B (fun g z => hB (ofInfinite F G g) z)
          X (hFiniteSmooth V hV.1 x.2)).symm
    · rintro ⟨T, hCompact, hFinite, hLie⟩
      obtain ⟨U, hU⟩ := adelicL2CuspidalEquivalenceReflection F G hPD hG K hK rho hN hrho
        hsmooth V W hV.1 hW.1 hV.2 hW.2 T hCompact hFinite hLie
      exact ⟨U, fun a x => hU a x ⟨R a x, hV.1.2.2.1 a x x.2⟩ rfl⟩

end Langlands.Global.RestrictionSplitCentre
