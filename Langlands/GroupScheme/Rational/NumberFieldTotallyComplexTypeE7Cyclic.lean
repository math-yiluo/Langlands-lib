import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7CubicTwistProof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7Inputs
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7SplitLineCentralizerVanishingProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticSplitIsotropy
import Langlands.GroupScheme.Rational.QuasiSplitIsotropicTwistSplitLineReduction
import Langlands.GroupScheme.Rational.QuasiSplitTypeE7Splitting
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison

/-! # Cyclic cocycle vanishing in type `E₇` over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem exists_closed_splitLine {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : ¬ IsAnisotropic H) :
    ∃ m : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H, IsClosedSubgroup m := by
  classical
  by_contra hnone
  apply hH
  apply isAnisotropic_iff.mpr
  intro I _ i hi
  refine ⟨fun x => ?_⟩
  let S := Spec (CommRingCat.of k)
  let a := CommGroupScheme.groupHom (splitTorus.single S I x)
  let p := CommGroupScheme.groupHom (splitTorus.proj S I x)
  have hap : a ≫ p = 𝟙 _ := by
    have h := splitTorus.single_comp_proj S I x x
    simp only [ite_true, eq_self] at h
    exact congrArg CommGroupScheme.groupHom h
  have hc : IsClosedImmersion (a.hom.hom.left ≫ p.hom.hom.left) := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, hap, Grp.id_hom_hom, Over.id_left]
    infer_instance
  let : IsSeparated ((splitTorus S I).X.hom) := fieldSeparated k _
  let : IsSeparated (p.hom.hom.left ≫ (Gm S).X.hom) := by
    rw [Over.w p.hom.hom]
    infer_instance
  let : IsSeparated p.hom.hom.left := IsSeparated.of_comp _ (Gm S).X.hom
  have ha : IsClosedSubgroup a := IsClosedImmersion.of_comp _ p.hom.hom.left
  exact hnone ⟨a ≫ i, ha.comp hi⟩

/-- Every cocycle of a quasi-split simply connected group of type `E₇` over a
totally complex number field is trivial on its finite Galois cover of degree
two or three. -/
theorem numberFieldTotallyComplexTypeE7Cyclic :
    NumberFieldTotallyComplexTypeE7CyclicStatement.{u} := by
  intro K _ _ hK G _ _ d e hsc habs hCartan hqs L _ _ _ _ hdeg ξ
  let : Smooth G.X.hom := hqs.isConnectedReductive.smooth
  obtain ⟨H, φ, hHa, hφ⟩ := finiteGaloisTwistExistence K L G G inferInstance
    (AutomorphicAction.conjugation (𝟙 G)) ξ
  let : IsAffineHom H.X.hom := hHa
  have hline : ∃ m : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H, IsClosedSubgroup m := by
    rcases hdeg with h2 | h3
    · let b := algebraBaseMap K L
      let B := GroupScheme.baseChange b
      let j : B.obj G ≅ B.obj H := φ.toBaseChangeIso
      have hscH : IsSimplyConnected H := (isSimplyConnected_fieldExtension_iff (K := L) H).mp
        (IsSimplyConnected.of_iso j.symm (isSimplyConnectedFieldExtension K L G hsc))
      let : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
      let : LocallyOfFiniteType H.X.hom := inferInstance
      obtain ⟨dH⟩ := titsIndexExistence K H hscH.isSemisimple
      obtain ⟨v, hv⟩ := dH.exists_cartanEquiv_of_separableClosureIso d
        (separableClosureIsoOfBaseChangeIso (k := K) (L := L) j.symm)
      let eH := v.trans e
      have hCartanH (a c : dH.Vertex) :
          dH.cartan a c = CartanMatrix.E 7 (eH a) (eH c) :=
        (hv a c).symm.trans (hCartan (v a) (v c))
      obtain ⟨T, t, ht, hmax⟩ := quasiSplitTypeE7Splitting K G d e hsc hCartan hqs
      let TL := (CommGroupScheme.baseChange b).obj T
      have hmaxL : IsMaximalTorus (T := TL) (B.map t) :=
        (maximalTorusBaseChange K L G T t hmax.1 hmax.2.1).mp hmax
      exact exists_closed_splitLine
        (numberFieldTotallyComplexTypeE7QuadraticSplitIsotropy K L hK h2 H dH eH hscH hCartanH
          ⟨TL, B.map t ≫ j.hom, ht.baseChange b, hmaxL.comp_iso j⟩)
    · exact numberFieldTotallyComplexTypeE7CubicTwistIsotropy
        K G d e hsc habs hCartan hqs L h3 ξ H φ hHa hφ
  obtain ⟨m, hm⟩ := hline
  obtain ⟨g, ν, hν, hmem⟩ :=
    quasiSplitIsotropicTwistSplitLineReductionOnCover K L hqs φ hφ m hm
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨C, j, hj, hCsm, hrep⟩ := torusCentralizer_hasSmoothClosedRepresentative ν
    ⟨isSplitTorus_gm, hν⟩ hqs.isConnectedReductive.smooth
  let : Mono j.hom.hom := hrep.1
  have hfac : ∀ {Z : Over (Spec (CommRingCat.of K))} (a b : Z ⟶ GaloisCocycle.cover K L),
      ∃ z : Z ⟶ C.X, z ≫ j.hom.hom = (ξ.twist g).toFun a b := by
    intro Z a b
    have h := hmem a b
    rw [← hrep.2] at h
    exact SubgroupFunctor.mem_range.1 h
  exact (numberFieldTotallyComplexTypeE7SplitLineCentralizerVanishing
    K G d e hsc habs hCartan hqs ν hν C j hj hCsm hrep L
    ((ξ.twist g).lift j hfac)).of_lift.of_twist

end Langlands.GroupScheme
