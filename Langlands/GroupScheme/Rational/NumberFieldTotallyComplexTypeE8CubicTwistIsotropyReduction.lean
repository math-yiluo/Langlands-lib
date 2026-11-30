import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexAnisotropicRankSeven
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6Isotropy
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CyclicReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8E7LeviIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianTypeD4Isotropy
import Langlands.GroupScheme.Rational.QuasiSplitTypeE8Splitting
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof
import Langlands.GroupScheme.Rational.TypeE8CubicSplitFactorDichotomy

/-! # Isotropy of cubic pure twists of quasi-split E₈ over totally complex number fields

Assuming that no simply connected absolutely almost-simple group of type `E₆` over a totally
complex number field is anisotropic, every pure twist of a quasi-split simply connected `E₈`
over a totally complex number field by a cocycle on a cubic Galois extension contains a closed
copy of `𝔾_m`. -/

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

/-- A simply connected group over a totally complex number field whose scalar extension to a
cubic Galois field has a split pinning numbered by the `E₈` Cartan matrix is isotropic, given
`E₆` isotropy and trialitarian `D₄` isotropy. -/
private theorem not_isAnisotropic_of_cubicSplit_typeE8
    (hE6 : NumberFieldTotallyComplexTypeE6IsotropyStatement.{u})
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F K : Type u} [Field F] [NumberField F] [IsTotallyComplex F]
    [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (hK : Module.finrank F K = 3)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hsc : IsSimplyConnected H)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (e : p.base.support ≃ Fin 8)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) :
    ¬ IsAnisotropic H := by
  intro hAni
  rcases typeE8CubicSplitFactorDichotomy F K hK H hAni hsc p e hE with
    ⟨L, _, _, _, _, Q, _, _, dQ, hscQ, habsQ, hAniQ, hRank, hA, hNotE7⟩ |
    ⟨A, _, hi, hA, hAniA, hdimA, D, hDaff, l, hl, hscD, hdimD, q, f, hCartan⟩
  · let : NumberField L := NumberField.of_module_finite F L
    have hL : IsTotallyComplex L := isTotallyComplex_of_algebra F L
    rcases dQ.hasCartanMatrix_E6_or_E7_of_rankSeven_anisotropic_nonTypeA hTri hL hscQ habsQ
        hAniQ hRank hA with ⟨u, hu⟩ | h7
    · exact hE6 L hL Q dQ u hscQ habsQ hu hAniQ
    · exact hNotE7 h7
  · let : IsAffineHom A.X.hom := hi.isAffineHom
    let : LocallyOfFiniteType A.X.hom := hi.locallyOfFiniteType
    let : IsAffineHom D.X.hom := hDaff
    exact not_isAnisotropic_of_cubicBaseChange_closed_typeE7 hTri
      (inferInstance : IsTotallyComplex F) hK hA hdimA l hl hscD hdimD q f hCartan hAniA

/-- `E₆` isotropy over totally complex number fields implies isotropy of every cubic pure
twist of a quasi-split simply connected `E₈` over a totally complex number field. -/
def NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE6IsotropyStatement.{u} →
    NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement.{u}

theorem numberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction :
    NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReductionStatement.{u} := by
  intro hE6 F _ _ _ G _ _ d e hsc _ hE hqs K _ _ _ _ hK _ H φ hH _
  let : IsAffineHom H.X.hom := hH
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let j : B.obj G ≅ B.obj H := φ.toBaseChangeIso
  have hscH := (isSimplyConnected_fieldExtension_iff (K := K) H).mp
    ((isSimplyConnectedFieldExtension F K G hsc).of_iso j.symm)
  let : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  obtain ⟨S, s, hS, hs⟩ := quasiSplitTypeE8Splitting F G d e hsc hE hqs
  have hsK := (maximalTorusBaseChange F K G S s hs.1 hs.2.1).mp hs
  have hsplit : HasSplitMaximalTorus (B.obj H) :=
    ⟨(CommGroupScheme.baseChange b).obj S, B.map s ≫ j.hom, hS.baseChange b, hsK.comp_iso j⟩
  obtain ⟨dH⟩ := titsIndexExistence F H hscH.isSemisimple
  obtain ⟨v, hv⟩ := d.exists_vertexEquiv_cartan_of_separableBaseChangeIso dH j
  let eH := v.symm.trans e
  have hE' (a b : dH.Vertex) : dH.cartan a b = CartanMatrix.E 8 (eH a) (eH b) := by
    simpa only [eH, Equiv.trans_apply, Equiv.apply_symm_apply] using
      (hv (v.symm a) (v.symm b)).trans (hE (v.symm a) (v.symm b))
  let E := SeparableClosure F
  let f : K →ₐ[F] E := IsSepClosed.lift
  let : Algebra K E := f.toRingHom.toAlgebra
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨p, eK, hEK⟩ := dH.exists_numbered_splitPinning eH (CartanMatrix.E 8) hE' hsplit
  have hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} :=
    numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
      (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
        totallyComplexQuasiSplitTrialitarianCocycleVanishing)
  exact exists_closedGm_of_not_isAnisotropic
    (not_isAnisotropic_of_cubicSplit_typeE8 hE6 hTri hK H hscH p eK hEK)

end Langlands.GroupScheme
