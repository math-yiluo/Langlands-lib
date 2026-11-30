import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexAnisotropicRankSix
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7CyclicReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7E6LeviIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianTypeD4Isotropy
import Langlands.GroupScheme.Rational.NumberFieldTypeAOneHasseReduction
import Langlands.GroupScheme.Rational.QuasiSplitTypeE7Splitting
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof
import Langlands.GroupScheme.Rational.TypeE7CubicSplitFactorDichotomy

/-! # Isotropy of cubic pure twists of quasi-split E₇ over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private theorem exists_closedGm_of_not_isAnisotropic
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : ¬ IsAnisotropic G) :
    ∃ μ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, IsClosedSubgroup μ := by
  classical
  by_contra h
  apply hG
  apply isAnisotropic_iff.mpr
  intro I _ i hi
  refine ⟨fun a => h ?_⟩
  let S := Spec (CommRingCat.of k)
  let : IsAffineHom (splitTorus S I).X.hom := isAffineHom_splitTorus S I
  let A : I → GroupScheme S := fun _ => (Gm S).toGrp
  exact ⟨piSingle A a ≫ i, (isClosedSubgroup_piSingle A a).comp hi⟩

private theorem not_isAnisotropic_of_cubicSplit_typeE7
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F K : Type u} [Field F] [NumberField F] [IsTotallyComplex F]
    [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (hK : Module.finrank F K = 3)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hsc : IsSimplyConnected H)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (e : p.base.support ≃ Fin 7)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) :
    ¬ IsAnisotropic H := by
  intro hAni
  rcases typeE7CubicSplitFactorDichotomy F K hK H hAni hsc p e hE with
    ⟨L, _, _, _, _, Q, _, _, d, hscQ, habsQ, hAniQ, hRank, hA, hNotE6⟩ |
    ⟨A, _, hi, hA, hAniA, hdimA, D, hDaff, l, hl, hscD, hdimD, q, f, hCartan⟩
  · let : NumberField L := NumberField.of_module_finite F L
    exact hNotE6 (d.hasCartanMatrix_E6_of_small_anisotropic_nonTypeA hTri
      (isTotallyComplex_of_algebra F L) hscQ habsQ hAniQ hRank hA)
  · let : IsAffineHom A.X.hom := hi.isAffineHom
    let : LocallyOfFiniteType A.X.hom := hi.locallyOfFiniteType
    let : IsAffineHom D.X.hom := hDaff
    exact not_isAnisotropic_of_cubicBaseChange_closed_typeE6 hTri (inferInstance : IsTotallyComplex F)
      hK hA hdimA l hl hscD hdimD q f hCartan hAniA

/-- Every cubic pure twist in the stated quasi-split E₇ setting contains a
closed multiplicative group over the totally complex ground field. -/
theorem numberFieldTotallyComplexTypeE7CubicTwistIsotropy :
    NumberFieldTotallyComplexTypeE7CubicTwistIsotropyStatement.{u} := by
  intro F _ _ _ G _ _ d e hsc _ hE hqs K _ _ _ _ hK _ H φ hH _
  let : IsAffineHom H.X.hom := hH
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let j : B.obj G ≅ B.obj H := φ.toBaseChangeIso
  have hscH := (isSimplyConnected_fieldExtension_iff (K := K) H).mp
    ((isSimplyConnectedFieldExtension F K G hsc).of_iso j.symm)
  let : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  obtain ⟨S, s, hS, hs⟩ := quasiSplitTypeE7Splitting F G d e hsc hE hqs
  have hsK := (maximalTorusBaseChange F K G S s hs.1 hs.2.1).mp hs
  have hsplit : HasSplitMaximalTorus (B.obj H) :=
    ⟨(CommGroupScheme.baseChange b).obj S, B.map s ≫ j.hom, hS.baseChange b, hsK.comp_iso j⟩
  obtain ⟨dH⟩ := titsIndexExistence F H hscH.isSemisimple
  obtain ⟨v, hv⟩ := d.exists_vertexEquiv_cartan_of_separableBaseChangeIso dH j
  let eH := v.symm.trans e
  have hE' (a b : dH.Vertex) : dH.cartan a b = CartanMatrix.E 7 (eH a) (eH b) := by
    simpa only [eH, Equiv.trans_apply, Equiv.apply_symm_apply] using
      (hv (v.symm a) (v.symm b)).trans (hE (v.symm a) (v.symm b))
  let E := SeparableClosure F
  let f : K →ₐ[F] E := IsSepClosed.lift
  let : Algebra K E := f.toRingHom.toAlgebra
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨p, eK, hEK⟩ := dH.exists_numbered_splitPinning eH (CartanMatrix.E 7) hE' hsplit
  have hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} :=
    numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
      (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
        totallyComplexQuasiSplitTrialitarianCocycleVanishing)
  exact exists_closedGm_of_not_isAnisotropic
    (not_isAnisotropic_of_cubicSplit_typeE7 hTri hK H hscH p eK hEK)

end Langlands.GroupScheme
