import Langlands.Global.IntertwiningDifference.Family
import Langlands.Global.IntertwiningDifference.StandardData
import Langlands.Global.AdelicEisensteinGeometricLemmaProof
import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Representation.LanglandsClassification.StandardParabolicDatum
import Langlands.Geometry.Building.SpecialCompactLevi
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # Summands of the constant-term formula for minimal Weyl representatives -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffine P.X.left] [IsAffine V.X.left] [IsClosedImmersion (iV ≫ q).hom.hom.left] in
/-- Let `G` be connected reductive with maximal split torus `i`, generic cocharacter `ν` and a
Coxeter system realizing the relative Weyl group. Let `p`, `q` be closed immersions whose images
are the standard parabolics of `Pf`, `Qf`, with rational Levi subgroups whose images are the
standard Levis and with geometric unipotent radicals, and let `K` have Iwasawa coverage for the
minimal standard parabolic. For a normalizer point `n` whose Weyl element is minimal in its double
coset (`IsMinimal cs Qf Pf`), the standard parabolics of the geometric lemma give a summand of the
constant-term formula with representative `n`. -/
theorem exists_standardSummand (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (Pf Qf : Finset (SimpleRoot i ν))
    [IsClosedImmersion q.hom.hom.left]
    (hp : SubgroupFunctor.range p = standardParabolic i ν (rootSet i ν Pf))
    (hl : IsRationalLeviSubgroup l)
    (hlp : SubgroupFunctor.range (l ≫ p) = standardLevi i ν (rootSet i ν Pf))
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hq : SubgroupFunctor.range q = standardParabolic i ν (rootSet i ν Qf))
    (hl' : IsRationalLeviSubgroup l')
    (hlq : SubgroupFunctor.range (l' ≫ q) = standardLevi i ν (rootSet i ν Qf))
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    {CM : CoxeterMatrix (SimpleRoot i ν)} (cs : CoxeterSystem CM (relativeWeylGroup i))
    (hcs : IsRelativeWeylCoxeterRealization i ν cs) (n : normalizerPoints i)
    (hmin : IsMinimal cs Qf Pf (QuotientGroup.mk n)) :
    ∃ S : ConstantTermSummand p iU q iV l' i K, S.w = n.val := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hdat, hIw, c₀, hW₀⟩ :=
    eisensteinGeometricLemmaDatum_of_minimal F G hG T i hi ν hν cs hcs Pf Qf n hmin
  have hP₁sub : (intersectionSubset cs Qf Pf (QuotientGroup.mk n)) ⊆ Pf := intersectionSubset_subset cs Qf Pf _
  have hQ₁sub : (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹) ⊆ Qf := intersectionSubset_subset cs Pf Qf _
  have hP₁J := rootSet_subset i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n))
  have hQ₁J := rootSet_subset i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹)
  have hPfJ := rootSet_subset i ν Pf
  have hQfJ := rootSet_subset i ν Qf
  -- factorizations of the standard parabolics through `P` and `Q`
  let eP : Standard.parabolicScheme i ν (rootSet i ν Pf) ⟶ P :=
    (isRepresentedBy_range_of_isClosedImmersion p).liftOfLE
      (Standard.parabolicHom i ν (rootSet i ν Pf))
      (by rw [hp]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.le)
  have heP : eP ≫ p = Standard.parabolicHom i ν (rootSet i ν Pf) :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  let eQ : Standard.parabolicScheme i ν (rootSet i ν Qf) ⟶ Q :=
    (isRepresentedBy_range_of_isClosedImmersion q).liftOfLE
      (Standard.parabolicHom i ν (rootSet i ν Qf))
      (by rw [hq]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.le)
  have heQ : eQ ≫ q = Standard.parabolicHom i ν (rootSet i ν Qf) :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  have hfp : (f₀ ≫ eP) ≫ p = Standard.parabolicHom i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n))) := by
    rw [Category.assoc, heP, hf₀]
  have hgq : (g₀ ≫ eQ) ≫ q = Standard.parabolicHom i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹)) := by
    rw [Category.assoc, heQ, hg₀]
  have hstrP := Standard.parabolicStructure i ν hG hi hν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n))) hP₁J
  have hstrQ := Standard.parabolicStructure i ν hG hi hν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹)) hQ₁J
  have hord := standardParabolicOrder F G hG T i hi ν hν
  -- ranges of the radicals
  have hUrange : SubgroupFunctor.range (iU ≫ p) = standardUnipotent i ν (rootSet i ν Pf) :=
    range_radical_eq_standardUnipotent hG hi hν hPfJ hp hl hlp hU
  have hVrange : SubgroupFunctor.range (iV ≫ q) = standardUnipotent i ν (rootSet i ν Qf) :=
    range_radical_eq_standardUnipotent hG hi hν hQfJ hq hl' hlq hV
  have hstdU (J : Set (characterLattice T)) :
      SubgroupFunctor.range (Standard.unipotentToParabolic i ν J ≫
        Standard.parabolicHom i ν J) = standardUnipotent i ν J := by
    rw [Standard.unipotentToParabolic_comp]
    exact (Standard.isRepresentedBy_unipotentHom i ν J).2
  have hstdL (J : Set (characterLattice T)) :
      SubgroupFunctor.range (Standard.leviToParabolic i ν J ≫
        Standard.parabolicHom i ν J) = standardLevi i ν J := by
    rw [Standard.leviToParabolic_comp]
    exact (Standard.isRepresentedBy_leviHom i ν J).2
  have hclosedStd (J : Set (characterLattice T)) :
      IsClosedImmersion (Standard.parabolicHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_parabolicHom i ν J
  refine ⟨{
    w := n.val
    P' := Standard.parabolicScheme i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    U' := Standard.unipotentScheme i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    Q' := Standard.parabolicScheme i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    V' := Standard.unipotentScheme i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    M₁ := Standard.leviScheme i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    M₁' := Standard.leviScheme i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    f := f₀ ≫ eP
    iU' := Standard.unipotentToParabolic i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    g' := g₀ ≫ eQ
    iV' := Standard.unipotentToParabolic i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    l₁ := Standard.leviToParabolic i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    l₁' := Standard.leviToParabolic i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    c := c₀
    τ := Standard.leviTorusHom i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
    τ' := Standard.leviTorusHom i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))
    affineP' := by
      have := hclosedStd (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))
      exact isAffine_of_isAffineHom (Standard.parabolicHom i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))).hom.hom.left
    affineU' := by
      have : IsClosedImmersion (Standard.unipotentHom i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))).hom.hom.left :=
        Standard.isClosedSubgroup_unipotentHom i ν _
      exact isAffine_of_isAffineHom (Standard.unipotentHom i ν (rootSet i ν (intersectionSubset cs Qf Pf (QuotientGroup.mk n)))).hom.hom.left
    affineV' := by
      have : IsClosedImmersion (Standard.unipotentHom i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))).hom.hom.left :=
        Standard.isClosedSubgroup_unipotentHom i ν _
      exact isAffine_of_isAffineHom (Standard.unipotentHom i ν (rootSet i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹))).hom.hom.left
    affineHomV' := IsClosedSubgroup.isAffineHom (Standard.isClosedSubgroup_unipotentHom i ν _)
    finiteTypeV' := IsClosedSubgroup.locallyOfFiniteType
      (Standard.isClosedSubgroup_unipotentHom i ν _)
    closedP := by rw [hfp]; exact hclosedStd _
    closedU := by
      rw [hfp, Standard.unipotentToParabolic_comp]
      exact Standard.isClosedSubgroup_unipotentHom i ν _
    closedV := by
      rw [hgq, Standard.unipotentToParabolic_comp]
      exact Standard.isClosedSubgroup_unipotentHom i ν _
    parabolicP := by rw [hfp]; exact hstrP.1
    radicalU := hstrP.2.2.1
    parabolicQ := by rw [hgq]; exact hstrQ.1
    radicalV := hstrQ.2.2.1
    datum := by
      constructor
      · rw [hfp, rationalImage_eq_of_range_eq p (Standard.parabolicHom i ν (rootSet i ν Pf))
          (by rw [hp]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.symm),
          rationalImage_eq_of_range_eq q (Standard.parabolicHom i ν (rootSet i ν Qf))
          (by rw [hq]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.symm),
          rationalImage_eq_of_range_eq (iU ≫ p) (Standard.unipotentToParabolic i ν
            (rootSet i ν Pf) ≫ Standard.parabolicHom i ν (rootSet i ν Pf))
          (by rw [hUrange, hstdU]), ← hf₀]
        exact hdat.rationalImage_left
      · rw [hgq, rationalImage_eq_of_range_eq p (Standard.parabolicHom i ν (rootSet i ν Pf))
          (by rw [hp]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.symm),
          rationalImage_eq_of_range_eq q (Standard.parabolicHom i ν (rootSet i ν Qf))
          (by rw [hq]; exact (Standard.isRepresentedBy_parabolicHom i ν _).2.symm),
          rationalImage_eq_of_range_eq (iV ≫ q) (Standard.unipotentToParabolic i ν
            (rootSet i ν Qf) ≫ Standard.parabolicHom i ν (rootSet i ν Qf))
          (by rw [hVrange, hstdU]), ← hg₀]
        exact hdat.rationalImage_right
    iwasawa := by rw [hfp, ← hf₀]; exact (hIw K hK₀).1
    levi := hstrP.2.1
    weyl := by rw [hfp, hgq]; exact hW₀
    τ_comp := by rw [hfp, Standard.leviToParabolic_comp, Standard.leviTorusHom_comp]
    τ'_comp := by rw [hgq, Standard.leviToParabolic_comp, Standard.leviTorusHom_comp]
    normalizing := n.property
    radical_le := by
      rw [hVrange, hgq, hstdU]
      exact ((hord.1 _ _ hQ₁J hQfJ).2 ((rootSet_subset_iff i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹) Qf).2 hQ₁sub)).2
    levi_le := by
      rw [hlq, hgq, hstdL]
      exact ((hord.1 _ _ hQ₁J hQfJ).2 ((rootSet_subset_iff i ν (intersectionSubset cs Pf Qf (QuotientGroup.mk n)⁻¹) Qf).2 hQ₁sub)).1 }, rfl⟩

end Langlands.Global
