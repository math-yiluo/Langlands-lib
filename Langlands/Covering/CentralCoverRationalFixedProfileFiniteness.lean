import Langlands.Automorphic.GroupSchemeStandardConstantTermCuspidality
import Langlands.Covering.CentralCoverFixedProfileConstantTerm
import Langlands.Covering.CentralCoverFixedProfileCuspidalFiniteness
import Langlands.Covering.CentralCoverParabolicFinitenessFromLevi
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Global.AdelicIwasawaWithInfiniteCompact
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Reductive.SplitLeviGluingSimpleGeneration

/-! # Rational fixed-profile finiteness on finite central coverings -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

section InductionStep

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

omit [NumberField F] in
private theorem standardLevi_lieDimension_lt (P : StandardParabolicFamily F G)
    (I : StandardIndex F G P.i P.ν) (hI : I < P.top) :
    haveI := (P.isCompatible I).levi.isConnectedReductive.isAffineHom
    Lie.dimension (P.M I) < Lie.dimension G := by
  let hl := (P.isCompatible I).levi
  let : IsAffineHom (P.M I).X.hom := hl.isConnectedReductive.isAffineHom
  let : Smooth (P.M I).X.hom := hl.isConnectedReductive.smooth
  apply Lie.dimension_lt_of_proper_closedSubgroup (P.l I ≫ P.p I)
    (hl.isClosedSubgroup.comp (P.isCompatible I).parabolic.isClosedSubgroup)
  intro hIso
  let := hIso
  have hrange := SubgroupFunctor.range_comp_le (P.l I) (P.p I)
  rw [LeviGluing.range_eq_top_of_isIso] at hrange
  apply (not_le_of_gt hI)
  apply (P.le_iff_range_le P.top I).mpr
  rw [standardParabolicFamily_range_top P]
  exact hrange

set_option maxHeartbeats 2400000 in
private theorem rationalFiniteness_of_proper_levis (hG : IsConnectedReductive G)
    (hLevi : ∀ (M : GroupScheme (Spec (CommRingCat.of F))) (hM : IsConnectedReductive M),
      haveI := hM.isAffineHom
      haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
      Lie.dimension M < Lie.dimension G → CoverRationalFixedProfileFinitenessFor.{u, max u v} F M) :
    CoverRationalFixedProfileFinitenessFor.{u, max u v} F G := by
  classical
  intro _ E _ _ _ π σ hπ hσ N d rho hN hρ hsmooth hcalc L hL hLcomp H hH J hJ W hW V hRat hAnn hProf hGrowth
  obtain ⟨P, lifts, hCuspidal⟩ :=
    coverFixedProfileCuspidalFiniteness hπ hσ hsmooth hcalc rho hG hN hρ
  let Idx := StandardIndex F G P.i P.ν
  let Proper := {I : Idx // I < P.top}
  let : Fintype Idx :=
    ((P.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots P.i P.ν).finite_subsets).fintype
  let : Finite Proper := Finite.of_injective Subtype.val Subtype.val_injective
  have hTerms (I : Proper) :
      ∃ C : V →ₗ[ℂ] coverSmoothLevel π L,
        (∀ f : V, (C f).val = lifts.constantTerm I.val f.val.val) ∧
        FiniteDimensional ℂ (LinearMap.range C) := by
    let Q := I.val
    let p := P.p Q
    let iU := P.iU Q
    let l := P.l Q
    let hp := (P.isCompatible Q).parabolic
    let hl := (P.isCompatible Q).levi
    let hu := P.isUnipotentRadical Q
    have hmul := hl.isIso_subgroupMultiplication_of_radical hu
    let jU : parabolicUnipotentImage F p iU →* E := lifts.representedRadicalLift Q
    let hjU : IsUnipotentLift π σ _ jU := lifts.isLift_representedRadicalLift Q
    let : IsClosedImmersion (iU ≫ p).hom.hom.left := P.closedU Q
    obtain ⟨C, hVal, hLeft, hCenter, hComp, hGrow⟩ :=
      coverFixedProfileConstantTerm hπ hσ iU l jU hjU hsmooth hcalc rho hu hN
        L hL H J W hW V hRat hAnn hProf hGrowth
    refine ⟨C, ?_, ?_⟩
    · intro f
      rw [hVal f]
      exact lifts.coverSubgroupConstantTerm_representedRadicalLift Q f.val.val
    · obtain ⟨K, hK, hInf⟩ := iwasawaWithInfiniteCompact F G (P.P Q) p hG hp H hH
      subst H
      have hAt : CoverRationalFixedProfileFinitenessFor.{u, max u v} F (P.M Q) :=
        hLevi _ hl.isConnectedReductive (standardLevi_lieDimension_lt P Q I.property)
      refine coverParabolicFinitenessFromLevi hπ hσ iU l hjU hsmooth hcalc rho
        hG hp hu hl hmul hAt hN hρ K hK.1 hK.isIwasawaCompact L hL hLcomp J hJ W hW
        (LinearMap.range C) ?_ ?_ ?_ ?_
      · rintro _ ⟨f, rfl⟩
        exact hLeft f
      · rintro _ ⟨f, rfl⟩
        exact hCenter f
      · rintro _ ⟨f, rfl⟩
        exact hComp f
      · rintro _ ⟨f, rfl⟩
        exact hGrow f
  choose CT hCT hFinite using hTerms
  let : ∀ I : Proper, FiniteDimensional ℂ (LinearMap.range (CT I)) := hFinite
  let Image := ∀ I : Proper, LinearMap.range (CT I)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Image := Module.addCommMonoidToAddCommGroup ℂ
  let hImage : FiniteDimensional ℂ Image :=
    FiniteDimensional.finiteDimensional_pi' ℂ (fun I : Proper => ↥(LinearMap.range (CT I)))
  let C : V →ₗ[ℂ] Image := LinearMap.pi fun I => (CT I).rangeRestrict
  let V₀ := (LinearMap.ker C).map V.subtype
  have hV₀ : V₀ ≤ V := by
    rintro _ ⟨f, _, rfl⟩
    exact f.property
  have hCusp (f : coverSmoothLevel π L) (hf : f ∈ V₀) :
      lifts.IsCuspidalAlong P.top f.val := by
    obtain ⟨g, hg, rfl⟩ := hf
    intro I hI
    let q : Proper := ⟨I, hI⟩
    have hg₀ : C g = 0 := (LinearMap.mem_ker (f := C)).mp hg
    have h := congrArg (fun y : Image => (y q).val.val) hg₀
    change (CT q g).val = 0 at h
    exact (hCT q g).symm.trans h
  let : FiniteDimensional ℂ V₀ :=
    hCuspidal L hL H hH J hJ W hW V₀ (fun f hf => hRat f (hV₀ hf))
      (fun f hf => hAnn f (hV₀ hf)) (fun f hf => hProf f (hV₀ hf))
      (fun f hf => hGrowth f (hV₀ hf)) hCusp
  let : Module.Finite ℂ (LinearMap.ker C) :=
    Module.Finite.equiv (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).symm
  let : FiniteDimensional ℂ (LinearMap.range C) :=
    @FiniteDimensional.finiteDimensional_submodule ℂ Image _ _ _ hImage (LinearMap.range C)
  let : Module.Finite ℂ (V ⧸ LinearMap.ker C) := Module.Finite.equiv C.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker C)

end InductionStep

/-- Every connected reductive group over a number field has rational fixed-profile
finiteness on its finite central adelic coverings. -/
def CoverRationalFixedProfileFinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left],
    CoverRationalFixedProfileFinitenessFor.{u, max u v} F G

set_option maxHeartbeats 900000 in
theorem coverRationalFixedProfileFiniteness : CoverRationalFixedProfileFinitenessStatement.{u, v} := by
  intro F _ _ G _ hG
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let motive (B : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
    ∀ hB : IsConnectedReductive B,
      haveI := hB.isAffineHom
      haveI : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
      CoverRationalFixedProfileFinitenessFor.{u, max u v} F B
  have h : motive G := by
    refine smoothConnectedAffineGroup_lieDimension_induction motive ?_ G
    intro B _ _ _ ih hB
    let : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
    apply rationalFiniteness_of_proper_levis hB
    intro M hM
    let : Smooth M.X.hom := hM.smooth
    let : IsAffineHom M.X.hom := hM.isAffineHom
    let : ConnectedSpace M.X.left := hM.connectedSpace
    intro hLt
    exact ih M hLt hM
  exact @h hG hG

end Langlands.Covering.CentralCover
