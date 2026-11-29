import Langlands.Representation.Exponents.RepresentedParabolicRootSigns
import Langlands.GroupScheme.Rational.LeviPreimageSolvableRadical
import Langlands.GroupScheme.Rational.LeviMultiplication
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.Exponents.LeviConjugateEmbedding
import Langlands.Representation.Exponents.LeviParabolicExtensionProof
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction

/-! # Actual parabolic data of dynamic parabolics

For a cocharacter `χ` of a connected reductive group, the dynamic parabolic, centralizer and
contracting subgroup are an actual rational parabolic, a rational Levi of it and a geometric
unipotent radical, with the multiplication isomorphism. When the centralizer is the image of
a given closed subgroup `M`, the Levi can be taken with source `M`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

section DynamicData

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The dynamic parabolic, centralizer and contracting subgroup of a cocharacter of a
connected reductive group form an actual parabolic datum. -/
theorem exists_dynamicParabolicDatum (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    ∃ (P L U : GroupScheme (Spec (CommRingCat.of k))) (p : P ⟶ G) (l : L ⟶ P) (r : U ⟶ P),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧
      LeviSubgroup.IsGeometricUnipotentRadical r ∧ IsIso (subgroupMultiplication l r) ∧
      SubgroupFunctor.range p = Dynamic.parabolic χ ∧
      SubgroupFunctor.range (l ≫ p) = Dynamic.centralizer χ ∧
      SubgroupFunctor.range (r ≫ p) = Dynamic.unipotent χ := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hP := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hZ := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hU := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hpc := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hp : IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ) :=
    (parabolicDynamic k G hG _ _ hpc).mpr ⟨χ, hP.2⟩
  let l := hP.factorHom (Dynamic.Affine.centralizerHom χ)
    (by rw [hZ.2]; exact Dynamic.centralizer_le_parabolic χ)
  let r := hP.factorHom (Dynamic.Affine.unipotentHom χ)
    (by rw [hU.2]; exact Dynamic.unipotent_le_parabolic χ)
  have hl : l ≫ Dynamic.Affine.parabolicHom χ = Dynamic.Affine.centralizerHom χ :=
    hP.factorHom_comp _ _
  have hr : r ≫ Dynamic.Affine.parabolicHom χ = Dynamic.Affine.unipotentHom χ :=
    hP.factorHom_comp _ _
  have hZred := dynamicCentralizerReductive k G hG χ _ (Dynamic.Affine.centralizerHom χ)
    (Dynamic.Affine.isClosedSubgroup_centralizerHom χ) hZ
  have hrad := Dynamic.isGeometricUnipotentRadical_of_centralizer χ
    (Dynamic.Affine.centralizerHom χ) _ r hP (by rw [hr]; exact hU) hZ hZred
  have hlevi := Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical hP hZ hU l r hl hr
    hZred hrad
  have := hlevi.isAffineHom
  refine ⟨_, _, _, Dynamic.Affine.parabolicHom χ, l, r, hp, hlevi,
    hrad.leviSubgroup, Dynamic.isIso_subgroupMultiplication hP hZ hU l r hl hr, hP.2, ?_, ?_⟩
  · rw [hl]; exact hZ.2
  · rw [hr]; exact hU.2

/-- If the dynamic centralizer of `χ` is the image of a closed subgroup `e : M → G`, the
dynamic parabolic is an actual parabolic with a rational Levi map from `M` composing to `e`. -/
theorem exists_parabolicDatum_of_centralizer_eq (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {M : GroupScheme (Spec (CommRingCat.of k))}
    (e : M ⟶ G) (he : IsClosedSubgroup e)
    (hZ : SubgroupFunctor.range e = Dynamic.centralizer χ) :
    ∃ (P U : GroupScheme (Spec (CommRingCat.of k))) (p : P ⟶ G) (lM : M ⟶ P) (r : U ⟶ P),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup lM ∧
      LeviSubgroup.IsGeometricUnipotentRadical r ∧ IsIso (subgroupMultiplication lM r) ∧
      lM ≫ p = e ∧ SubgroupFunctor.range p = Dynamic.parabolic χ ∧
      SubgroupFunctor.range (r ≫ p) = Dynamic.unipotent χ := by
  obtain ⟨P, L, U, p, l, r, hp, hl, hr, hmul, hPp, hPl, hPr⟩ := exists_dynamicParabolicDatum hG χ
  have : IsClosedImmersion e.hom.hom.left := he
  have hlpc : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpc
  have hRe : (Dynamic.centralizer χ).IsRepresentedBy e := ⟨Over.mono_of_mono_left _, hZ⟩
  have hRl : (Dynamic.centralizer χ).IsRepresentedBy (l ≫ p) := ⟨Over.mono_of_mono_left _, hPl⟩
  let θ : M ≅ L := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hRe hRl
  have hθ : θ.hom ≫ l ≫ p = e := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hRe hRl
  exact ⟨P, U, p, θ.hom ≫ l, r, hp, hl.iso_comp θ, hr,
    isIso_subgroupMultiplication_iso_comp θ (l := l) (r := r) hmul, by rw [Category.assoc]; exact hθ, hPp, hPr⟩

end DynamicData

section Ranges

variable {S : Scheme.{u}} {H H' G : GroupScheme S}

/-- Postcomposition with a monomorphism reflects equality of ranges. -/
theorem range_eq_of_range_comp_eq (s : G ⟶ G') [Mono s.hom.hom] {a : H ⟶ G} {b : H' ⟶ G}
    (h : SubgroupFunctor.range (a ≫ s) = SubgroupFunctor.range (b ≫ s)) :
    SubgroupFunctor.range a = SubgroupFunctor.range b := by
  rw [← SubgroupFunctor.comap_map_of_mono s (SubgroupFunctor.range a),
    ← SubgroupFunctor.comap_map_of_mono s (SubgroupFunctor.range b),
    ← RepresentedParabolicLeviIntersection.range_comp_eq_map,
    ← RepresentedParabolicLeviIntersection.range_comp_eq_map, h]

end Ranges

section Realization

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {f : A ⟶ T}
  {M : GroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M} {e : M ⟶ G}

/-- With `f ≫ i = a ≫ e`, the cocharacter of `G` attached to `ν` is `ν ≫ a ≫ e`. -/
theorem rootCocharacter_eq (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e)
    (ν : cocharacterLattice A) :
    rootCocharacter i f ν = CommGroupScheme.groupHom ν ≫ a ≫ e := by
  change CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f ≫ i = _
  rw [hf]

/-- The Levi `M` centralizes every cocharacter of its split component. -/
theorem range_le_centralizer_rootCocharacter (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e)
    (hcent : torusCentralizer (a ≫ e) = SubgroupFunctor.range e) (ν : cocharacterLattice A) :
    SubgroupFunctor.range e ≤ Dynamic.centralizer (rootCocharacter i f ν) := by
  rw [rootCocharacter_eq hf, ← hcent]
  exact torusCentralizer_le_dynamicCentralizer (a ≫ e) (CommGroupScheme.groupHom ν)

/-- Every actual parabolic with Levi embedding `e` is the dynamic parabolic of a cocharacter
of the split component, whose centralizer is the image of `e`. -/
theorem exists_rootCocharacter_of_parabolic (hG : IsConnectedReductive G)
    (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e) (ha : IsSplitComponent a)
    {Q : GroupScheme (Spec (CommRingCat.of k))} {q : Q ⟶ G} {lQ : M ⟶ Q}
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ) (hQ : lQ ≫ q = e) :
    ∃ z : cocharacterLattice A,
      SubgroupFunctor.range q = Dynamic.parabolic (rootCocharacter i f z) ∧
      Dynamic.centralizer (rootCocharacter i f z) = SubgroupFunctor.range e := by
  obtain ⟨χ, hχ⟩ := (parabolicDynamic k G hG Q q hq.isClosedSubgroup).mp hq
  have : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
  obtain ⟨z, hzP, hzZ, -⟩ := hlQ.exists_splitComponentCocharacter_of_dynamicParabolic hG χ
    ⟨Over.mono_of_mono_left _, hχ⟩ ha
  refine ⟨z, ?_, ?_⟩
  · rw [rootCocharacter_eq hf, ← hQ]
    exact hzP.2
  · rw [rootCocharacter_eq hf, ← hQ]
    exact hzZ

/-- The centralizer of the presenting cocharacter of an actual parabolic with rational Levi
`lQ` is the image of that Levi. -/
theorem centralizer_rootCocharacter_eq (hG : IsConnectedReductive G)
    (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e)
    {Q : GroupScheme (Spec (CommRingCat.of k))} {q : Q ⟶ G} {lQ : M ⟶ Q}
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ) (hQ : lQ ≫ q = e)
    {z : cocharacterLattice A}
    (hz : SubgroupFunctor.range q = Dynamic.parabolic (rootCocharacter i f z)) :
    Dynamic.centralizer (rootCocharacter i f z) = SubgroupFunctor.range e := by
  have : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
  have hP : (Dynamic.parabolic ((CommGroupScheme.groupHom z ≫ a) ≫ lQ ≫ q)).IsRepresentedBy q :=
    ⟨Over.mono_of_mono_left _, by
      rw [hz, rootCocharacter_eq hf, ← hQ]
      simp only [Category.assoc]⟩
  have h := hlQ.centralizer_eq_of_dynamicParabolic hG (CommGroupScheme.groupHom z ≫ a) hP
  rw [rootCocharacter_eq hf, ← hQ]
  simpa only [Category.assoc] using h

end Realization

section Wall

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {f : A ⟶ T}
  {M : GroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M} {e : M ⟶ G}

/-- The wall of `mu`: the dynamic parabolic `P_mu = S U_mu` of `mu` as an actual parabolic datum,
with the factorization of `e` through its Levi `S`. -/
theorem exists_wallDatum (hG : IsConnectedReductive G)
    (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e) (he : IsClosedSubgroup e)
    (hcent : torusCentralizer (a ≫ e) = SubgroupFunctor.range e) (mu : cocharacterLattice A) :
    ∃ (Pmu S Umu : GroupScheme (Spec (CommRingCat.of k)))
      (pmu : Pmu ⟶ G) (lmu : S ⟶ Pmu) (rmu : Umu ⟶ Pmu) (mS : M ⟶ S),
      IsParabolicSubgroup pmu ∧ IsRationalLeviSubgroup lmu ∧
      LeviSubgroup.IsGeometricUnipotentRadical rmu ∧ IsIso (subgroupMultiplication lmu rmu) ∧
      SubgroupFunctor.range pmu = Dynamic.parabolic (rootCocharacter i f mu) ∧
      SubgroupFunctor.range (lmu ≫ pmu) = Dynamic.centralizer (rootCocharacter i f mu) ∧
      mS ≫ lmu ≫ pmu = e ∧ IsClosedSubgroup mS := by
  obtain ⟨Pmu, S, Umu, pmu, lmu, rmu, hpmu, hlmu, hrmu, hmulmu, hPmu, hSmu, -⟩ :=
    exists_dynamicParabolicDatum hG (rootCocharacter i f mu)
  have hsc : IsClosedSubgroup (lmu ≫ pmu) := hlmu.isClosedSubgroup.comp hpmu.isClosedSubgroup
  have : IsClosedImmersion (lmu ≫ pmu).hom.hom.left := hsc
  have hS : (Dynamic.centralizer (rootCocharacter i f mu)).IsRepresentedBy (lmu ≫ pmu) :=
    ⟨Over.mono_of_mono_left _, hSmu⟩
  let mS := hS.factorHom e (range_le_centralizer_rootCocharacter hf hcent mu)
  have hmS : mS ≫ lmu ≫ pmu = e := hS.factorHom_comp _ _
  exact ⟨Pmu, S, Umu, pmu, lmu, rmu, mS, hpmu, hlmu, hrmu, hmulmu, hPmu, hSmu, hmS,
    IsClosedSubgroup.of_comp hsc (by rw [hmS]; exact he)⟩

/-- In the Levi `S` of a wall, a cocharacter `w` of the split component whose centralizer is
`M` gives an actual parabolic of `S` with Levi `M`, whose image is `S ∩ P(w)`. -/
theorem exists_wallParabolic (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e)
    {S : GroupScheme (Spec (CommRingCat.of k))} (s : S ⟶ G) (hs : IsClosedSubgroup s)
    (hSred : IsConnectedReductive S) (mS : M ⟶ S) (hmS : mS ≫ s = e)
    (hmSc : IsClosedSubgroup mS) (w : cocharacterLattice A)
    (hZw : Dynamic.centralizer (rootCocharacter i f w) = SubgroupFunctor.range e) :
    ∃ (Q U : GroupScheme (Spec (CommRingCat.of k))) (q : Q ⟶ S) (mQ : M ⟶ Q) (u : U ⟶ Q),
      IsParabolicSubgroup q ∧ IsRationalLeviSubgroup mQ ∧
      LeviSubgroup.IsGeometricUnipotentRadical u ∧ IsIso (subgroupMultiplication mQ u) ∧
      mQ ≫ q = mS ∧
      SubgroupFunctor.range (q ≫ s) =
        SubgroupFunctor.range s ⊓ Dynamic.parabolic (rootCocharacter i f w) := by
  have : IsClosedImmersion s.hom.hom.left := hs
  have : Mono s.hom.hom := Over.mono_of_mono_left _
  let χS := CommGroupScheme.groupHom w ≫ a ≫ mS
  have hχS : χS ≫ s = rootCocharacter i f w := by
    rw [rootCocharacter_eq hf, ← hmS]
    simp only [χS, Category.assoc]
  have hZS : SubgroupFunctor.range mS = Dynamic.centralizer χS := by
    rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup χS s hs, hχS, hZw, ← hmS,
      RepresentedParabolicLeviIntersection.range_comp_eq_map,
      SubgroupFunctor.comap_map_of_mono]
  obtain ⟨Q, U, q, mQ, u, hq, hmQ, hu, hmul, hmQq, hQ, -⟩ :=
    exists_parabolicDatum_of_centralizer_eq hSred χS mS hmSc hZS
  refine ⟨Q, U, q, mQ, u, hq, hmQ, hu, hmul, hmQq, ?_⟩
  rw [RepresentedParabolicLeviIntersection.range_comp_eq_map, hQ,
    ← Dynamic.range_inf_parabolic χS s hs, hχS]

end Wall

section WallParabolics

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {f : A ⟶ T}
  {M : GroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M} {e : M ⟶ G}

open ParabolicGallery in
/-- **The two parabolics of the Levi of a wall.** Let `x` and `y` be regular and separated by
the wall of `mu`, with Levi `S` of the dynamic parabolic of `mu`. Every actual parabolic of
`S` with Levi embedding `M → S` has the range of the parabolic `Q_x` of `S` whose image is
`S ∩ P(x)` or of the one `Q_y` whose image is `S ∩ P(y)`. -/
theorem range_eq_or_range_eq_of_wall (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hfin : (haveI := hG.isAffineHom; relativeRoots i).Finite)
    (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e) (ha : IsSplitComponent a)
    (hcent : torusCentralizer (a ≫ e) = SubgroupFunctor.range e)
    {x y mu : cocharacterLattice A}
    (hx : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) x)
    (hy : IsRegular (haveI := hG.isAffineHom; rootFunctionals f i hfin) y)
    (hstep : IsFacetStep (haveI := hG.isAffineHom; rootFunctionals f i hfin) x y mu)
    {Pmu S Umu : GroupScheme (Spec (CommRingCat.of k))}
    (pmu : Pmu ⟶ G) (lmu : S ⟶ Pmu) (rmu : Umu ⟶ Pmu)
    (hpmu : IsParabolicSubgroup pmu) (hlmu : IsRationalLeviSubgroup lmu)
    (hrmu : LeviSubgroup.IsGeometricUnipotentRadical rmu)
    (hmulmu : IsIso (subgroupMultiplication lmu rmu))
    (hPmu : SubgroupFunctor.range pmu = Dynamic.parabolic (rootCocharacter i f mu))
    (mS : M ⟶ S) (hmS : mS ≫ lmu ≫ pmu = e)
    {Qx Qy : GroupScheme (Spec (CommRingCat.of k))} (qx : Qx ⟶ S) (qy : Qy ⟶ S)
    (hQx : SubgroupFunctor.range (qx ≫ lmu ≫ pmu) =
      SubgroupFunctor.range (lmu ≫ pmu) ⊓ Dynamic.parabolic (rootCocharacter i f x))
    (hQy : SubgroupFunctor.range (qy ≫ lmu ≫ pmu) =
      SubgroupFunctor.range (lmu ≫ pmu) ⊓ Dynamic.parabolic (rootCocharacter i f y)) :
    ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ S) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = mS →
        SubgroupFunctor.range pR = SubgroupFunctor.range qx ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range qy := by
  have := hG.isAffineHom
  intro R pR lR hpR hlR hRl
  have hsc : IsClosedSubgroup (lmu ≫ pmu) := hlmu.isClosedSubgroup.comp hpmu.isClosedSubgroup
  have : IsClosedImmersion (lmu ≫ pmu).hom.hom.left := hsc
  have : Mono (lmu ≫ pmu).hom.hom := Over.mono_of_mono_left _
  obtain ⟨W, rR, hrR, hmulR⟩ := hlR.exists_unipotentRadical
  obtain ⟨R', W', pR', nR', rR', hpR', hnR', -, -, hcomp', hle', hinf'⟩ :=
    leviParabolicExtension k G hG Pmu S Umu pmu lmu rmu hpmu hlmu hrmu hmulmu R M W pR lR rR
      hpR hlR hrR hmulR
  have he' : nR' ≫ pR' = e := by
    rw [hcomp', ← hmS, ← hRl]
    simp only [Category.assoc]
  obtain ⟨z, hzP, hzZ⟩ := exists_rootCocharacter_of_parabolic hG hf ha hpR' hnR' he'
  have hz : IsRegular (rootFunctionals f i hfin) z :=
    isRegular_of_centralizer_le hG hi hfin z fun mu' => by
      rw [hzZ]
      exact range_le_centralizer_rootCocharacter hf hcent mu'
  have hzmu := signs_of_parabolic_le hG hi hfin z mu (by rw [← hzP, ← hPmu]; exact hle')
  have hinf : SubgroupFunctor.range (pR ≫ lmu ≫ pmu) =
      SubgroupFunctor.range (lmu ≫ pmu) ⊓ Dynamic.parabolic (rootCocharacter i f z) := by
    rw [← hzP]
    exact hinf'
  rcases samePattern_or_of_isFacetStep (fun g hg => neg_mem_rootFunctionals hG hi hfin hg)
      hx hy hz hstep hzmu with h | h
  · left
    refine range_eq_of_range_comp_eq (lmu ≫ pmu) ?_
    rw [hinf, hQx, parabolic_eq_of_samePattern hG hi hfin hz hx h]
  · right
    refine range_eq_of_range_comp_eq (lmu ≫ pmu) ?_
    rw [hinf, hQy, parabolic_eq_of_samePattern hG hi hfin hz hy h]

end WallParabolics

end Langlands.Aubert.General.RepresentedParabolic
