import Langlands.GroupScheme.QuasiSemisimpleFixedStatement
import Langlands.GroupScheme.FixedNeutralReductive
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Absolute.KernelMaximalTorusIdentityComponent
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.BorelCompatibleRootDatumComparison
import Langlands.GroupScheme.Reductive.RegularCocharacterPinning
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Maximal tori of the neutral fixed group of a quasi-semisimple automorphism -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme

namespace QuasiSemisimpleFixed

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G B C : GroupScheme (Spec (CommRingCat.of k))}
  {T S : CommGroupScheme (Spec (CommRingCat.of k))}

set_option maxHeartbeats 1000000 in
/-- The positive coroot sum gives a fixed cocharacter with centralizer the
preserved torus, even when the action on its central part has infinite order. -/
theorem exists_fixed_cocharacter (hG : IsConnectedReductive G) (a : G ≅ G)
    (b : B ⟶ G) (t : T.toGrp ⟶ G) (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ a.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t) :
    ∃ z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
      z ≫ a.hom = z ∧ Dynamic.centralizer z = SubgroupFunctor.range t := by
  have := hG.isAffineHom
  obtain ⟨hB, hm, f, hf⟩ := hp
  have hT := hm.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have ht₁ : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨hm.2.1.mono_overHom, rfl⟩
  have ht₂ : (SubgroupFunctor.range t).IsRepresentedBy (t ≫ a.hom) :=
    ⟨(ht₁.comp_iso a).1, ht⟩
  let e : T ≅ T := CommGroupScheme.isoOfGroupIso (ht₂.isoOfIsRepresentedBy ht₁)
  have he : t ≫ a.hom = CommGroupScheme.groupHom e.hom ≫ t :=
    (ht₂.isoOfIsRepresentedBy_hom_comp ht₁).symm
  obtain ⟨ν, hν, hpar⟩ := (regularCocharacterBorel k G hG T t hT hm).2.2 B b f hB hf
  have hb' : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t)).comap a.inv =
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t) :=
    (hpar.comp_iso a).2.symm.trans (hb.trans hpar.2)
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistenceIndependent k G hG T hT t hm
  let := Fintype.ofFinite J
  have hreg : ∀ i, P.root' i ν ≠ 0 := by
    intro i
    change P.toLinearMap (P.root i) ν ≠ 0
    rw [hP.1]
    exact hν _ (hP.2.1 ▸ Set.mem_range_self i)
  obtain ⟨d, hd⟩ := Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support P ν hreg
  have hpos : ∀ i, d.IsPos i ↔ 0 < latticePairing T (P.root i) ν := by
    rw [← hP.1]
    apply RootPairing.Base.isPos_iff_positive_functional P d (P.flip.toLinearMap ν)
    intro i hi
    have hi' : i ∈ IsAddIndecomposable.baseOf P.root
        ((P.flip.toLinearMap ν) : _ →+ ℤ) := hd ▸ (show i ∈ (d.support : Set J) from hi)
    exact hi'.1
  let D := borelCompatibleRootDatumComparison hG hG hT hT hm hm d d a e he hP hP
    ν ν hν hν hpos hpos hb'
  let μ := BasedBorelExponent.positiveCorootSum P d
  have hμ : μ ≫ e.hom = μ :=
    (D.cocharacters μ).symm.trans
      (BasedBorelExponent.positiveCorootSum_coweightMap d d D.rootEquiv
        fun i => (D.simple_iff i).symm)
  refine ⟨CommGroupScheme.groupHom μ ≫ t, ?_,
    centralizer_comp_eq_range_of_isRegular hG hT t hm μ ?_⟩
  · rw [Category.assoc, he, ← Category.assoc]
    exact congrArg (fun x => CommGroupScheme.groupHom x ≫ t) hμ
  · intro χ hχ
    obtain ⟨i, rfl⟩ := hP.2.1.symm ▸ hχ
    rw [← hP.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero P d i

/-- A maximal torus of a subgroup containing a regular cocharacter has
maximal torus centralizer in the ambient group. -/
theorem centralizer_of_regular [Smooth C.X.hom] [IsAffineHom C.X.hom]
    [ConnectedSpace C.X.left] (j : C ⟶ G) (s : S.toGrp ⟶ C) (hs : IsMaximalTorus s)
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ C) (t : T.toGrp ⟶ G)
    (ht : IsMaximalTorus t)
    (hz : Dynamic.centralizer (z ≫ j) = SubgroupFunctor.range t) :
    ∃ t' : T.toGrp ⟶ G, IsMaximalTorus t' ∧ (torusCentralizer (s ≫ j)).IsRepresentedBy t' := by
  obtain ⟨w, hw⟩ := exists_homConjugate_of_isMaximalTorus hs z
  obtain ⟨g, hg⟩ := hw.comp j
  let e := G.innerIso g
  have hg' : (z ≫ j) ≫ e.hom = w ≫ s ≫ j := hg.trans (Category.assoc _ _ _)
  have hr : (Dynamic.centralizer (z ≫ j)).IsRepresentedBy t := ⟨ht.2.1.mono_overHom, hz.symm⟩
  have hrep : (Dynamic.centralizer (w ≫ s ≫ j)).IsRepresentedBy (t ≫ e.hom) := by
    rw [← hg', Dynamic.centralizer_eq_comap_of_iso ((z ≫ j) ≫ e.hom) e.symm,
      Iso.symm_hom, Dynamic.comp_hom_comp_inv]
    exact hr.comp_iso e
  have hle := torusCentralizer_le_dynamicCentralizer (s ≫ j) w
  have hf := (range_le_torusCentralizer (s ≫ j)).trans hle
  refine ⟨t ≫ e.hom, ht.comp_iso e, hrep.1, le_antisymm ?_ (hle.trans_eq hrep.2.symm)⟩
  exact range_le_torusCentralizer_of_factor _ _ (hrep.liftOfLE _ hf) (hrep.liftOfLE_comp _ hf)

end QuasiSemisimpleFixed

theorem quasiSemisimpleFixed : QuasiSemisimpleFixedStatement.{u} := by
  intro k _ _ _ G hG a B T b t hp hb ht C j hrep hj
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffineHom C.X.hom := hj.isAffineHom
  have : LocallyOfFiniteType C.X.hom := hj.locallyOfFiniteType
  have hC := affineCartierSmooth k C inferInstance inferInstance
  have hH := fixedNeutralReductive hG t hp.2.1 a ht j hrep
  refine ⟨hC, hH, ?_⟩
  intro S s hs
  obtain ⟨z, hfix, hz⟩ := QuasiSemisimpleFixed.exists_fixed_cocharacter hG a b t hp hb ht
  have hle := (range_le_endomorphismFixedSubgroup_iff a.hom z).mpr hfix
  obtain ⟨w, hw, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C
    isSplitTorus_gm (hrep.liftOfLE _ hle)
  obtain ⟨t', ht', hr⟩ := QuasiSemisimpleFixed.centralizer_of_regular
    (identityComponentι C ≫ j) s hs w t hp.2.1 (by
      rw [← Category.assoc, hw, hrep.liftOfLE_comp]
      exact hz)
  exact ⟨T, t', ht', hr⟩

end Langlands.GroupScheme
