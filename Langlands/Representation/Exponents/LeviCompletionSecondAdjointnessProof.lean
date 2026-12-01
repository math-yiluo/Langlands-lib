import Langlands.Representation.Exponents.LeviCompletionSecondAdjointnessStatement
import Langlands.Representation.Exponents.LeviOppositeJacquetNormalization
import Langlands.Representation.Aubert.General.ParabolicCompletionAdjunction
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Category.SmoothUniverseLiftLimits
import Langlands.Representation.Smooth.CompactCompletionSmooth
import Langlands.Representation.Exponents.LeviParabolicModulus
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Topology.CompactOpen.NeighborhoodBasis

noncomputable section

universe u v uH uL uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Langlands.CompactCompletion Langlands.AlgebraicGeometry.PointTopology

private def smoothPartPullbackEquiv
    {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {L : Type uL} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ L V) (e : H ≃ₜ* L) :
    Representation.Equiv ((smoothPart ρ).comp e.toMonoidHom)
      (smoothPart (ρ.comp e.toMonoidHom)) := by
  refine Representation.Equiv.mk (LinearEquiv.ofEq _ _ ?_) ?_
  · exact Submodule.ext fun x => (isSmoothVector_comp_continuousMulEquiv_iff ρ e x).symm
  · intro groupElement
    apply LinearMap.ext
    intro vector
    apply Subtype.ext
    rfl

set_option maxHeartbeats 2000000 in
theorem leviCompletionSecondAdjointness : LeviCompletionSecondAdjointnessStatement.{u, v} := by
  intro equivariance linearComparison k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar
    hmulbar hP hPP
  let : TopologicalSpace (rationalPoints M) := leviPointTopology m hm
  have := leviPoints_locallyCompactSpace p m hp hm
  have := leviPoints_nonarchimedeanGroup p m hp hm
  obtain ⟨comparison, _, _, comparison_action, comparison_map⟩ :=
    equivariance linearComparison k G hG P Pbar M N Nbar
      p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP
  let e := leviPointsEquiv p m hp hm
  let ebar := leviPointsEquiv pbar mbar hpbar hmbar
  have he (point : rationalPoints M) : (ebar point : rationalPoints G) = e point := by
    simp only [e, ebar, leviPointsEquiv_apply_coe, hP]
  have hPar := isClosed_pointImage p hp.isClosedSubgroup
  have hN := isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup
  let h := isSemidirectDecomposition_pointImage p m n hp.isClosedSubgroup hn hmul
  let RepG := SmoothRep.{0, u, max u v} ℂ (rationalPoints G)
  let R := leviUnnormalizedJacquetFunctor.{u, max u v} pbar mbar nbar hpbar hnbar hmbar
  let fixed : RepG ⥤ Rep.{max u v} ℂ (pointImage (m ≫ p)) :=
    fixedFunctor (pointImage (n ≫ p)) (pointImage (m ≫ p)).subtype
      (fun point => h.levi_le_normalizer point.property)
  let fixedSmooth := fixed ⋙ SmoothRep.smoothPartFunctor ℂ (pointImage (m ≫ p))
  let pullback := SmoothRep.pullbackFunctor.{u, u, max u v} e
  have hcofinal : CompactOpenCofinal (rationalPoints M) := fun K =>
    compactOpenSubgroupBasis (rationalPoints M) (K : Set (rationalPoints M))
      (K.isOpen.mem_nhds K.one_mem)
  let actionEquiv (π : RepG) : Representation.Equiv ((fixed.obj π).ρ.comp e.toMonoidHom)
      (representation (R.obj π).representation (R.obj π).isSmooth) := by
    refine Representation.Equiv.mk (comparison π) ?_
    intro point
    apply LinearMap.ext
    intro family
    obtain ⟨translated, htranslated, hcomparison⟩ := comparison_action π point family
    have hfixed : translated = ((fixed.obj π).ρ.comp e.toMonoidHom) point family := by
      apply Subtype.ext
      apply Subtype.ext
      change translated.val.val = translate π.representation (e point) family.val.val
      rw [← he]
      exact htranslated
    rw [hfixed] at hcomparison
    exact hcomparison
  let smoothComparison (π : RepG) :
      ((fixedSmooth ⋙ pullback).obj π).representation.Equiv
        (smoothPart (representation (R.obj π).representation (R.obj π).isSmooth)) :=
    (smoothPartPullbackEquiv (fixed.obj π).ρ e).trans (smoothPartMapEquiv (actionEquiv π))
  let recovery (π : RepG) := smoothCompletionEquiv (R.obj π).representation
    (R.obj π).isSmooth hcofinal
  let fixedToJacquet : fixedSmooth ⋙ pullback ≅ R :=
    NatIso.ofComponents (fun π => SmoothRep.mkIso
      ((smoothComparison π).trans (recovery π).symm)) (by
      intro π σ f
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro family
      apply (recovery σ).injective
      apply Subtype.ext
      change (recovery σ ((recovery σ).symm
          (smoothComparison σ (SmoothRep.hom ((fixedSmooth ⋙ pullback).map f) family)))).val =
        (recovery σ (SmoothRep.hom (R.map f) ((recovery π).symm (smoothComparison π family)))).val
      rw [(recovery σ).apply_symm_apply]
      have hmap := smoothCompletionEquiv_natural (R.obj π).representation (R.obj π).isSmooth
        hcofinal (R.obj σ).representation (R.obj σ).isSmooth (SmoothRep.hom (R.map f))
        ((recovery π).symm (smoothComparison π family))
      rw [← hmap]
      change (smoothComparison σ (SmoothRep.hom ((fixedSmooth ⋙ pullback).map f) family)).val =
        map (R.obj π).isSmooth (R.obj σ).isSmooth (SmoothRep.hom (R.map f))
          (recovery π ((recovery π).symm (smoothComparison π family))).val
      rw [(recovery π).apply_symm_apply]
      exact comparison_map π σ f family.val)
  let halfImage := HaarModulus.closedHalfCharacter (pointImage (n ≫ p)) hN
    (pointImage (m ≫ p)) h.levi_le_normalizer
  let twistImage := SmoothRep.twistFunctor halfImage
    (HaarModulus.isOpen_ker_closedHalfCharacter _ hN _ h.levi_le_normalizer)
  let halfLevi := leviInducingHalfCharacter p m n hp hn hm
  let twistLevi := SmoothRep.twistFunctor halfLevi.toMonoidHom halfLevi.isOpen_ker
  let twistPullback : (fixedSmooth ⋙ twistImage) ⋙ pullback ≅
      (fixedSmooth ⋙ pullback) ⋙ twistLevi :=
    NatIso.ofComponents (fun π => SmoothRep.mkIso (equivOfRepresentationEq
      (twist_comp halfImage (fixedSmooth.obj π).representation e.toMonoidHom))) (by
        intro π σ f
        apply ObjectProperty.hom_ext
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        rfl)
  let rightIso := twistPullback.trans ((Functor.isoWhiskerRight fixedToJacquet twistLevi).trans
    (leviOppositeJacquetNormalizationIso.{u, max u v} hG p m n hp hm hn
      pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP).symm)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  let : MeasurableSpace (rationalPoints G) := borel _
  have : BorelSpace (rationalPoints G) := ⟨rfl⟩
  let : LocallyCompactSpace (pointImage p) := hPar.locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient (pointImage p)) :=
    arbitraryParabolicQuotientCompact k G hG P p hp
  let completionAdj := h.normalizedInductionCompletionAdjunction.{u, v}
    (continuous_projection_pointImage p m n hp hm hn hmul) hPar
    (Measure.haar : Measure (rationalPoints G)) (Measure.haar : Measure (pointImage p))
    hN (isUnimodularModulus_pointImage_radical p n hp.isClosedSubgroup hn.1)
    (rationalPoints_modularCharacter_eq_one RationalPointFamily.rationalReductiveUnimodularity
      standardCocharacter hG)
    (modularCharacter_pointImage_of_unimodularity
      RationalPointFamily.rationalReductiveUnimodularity standardCocharacter hG
      p m n hp hm hn hmul)
  exact ⟨((SmoothRep.pullbackEquivalence.{u, u, max u v} e).symm.toAdjunction.comp
    completionAdj).ofNatIsoRight rightIso⟩

end Langlands.Aubert.General.RepresentedParabolic
