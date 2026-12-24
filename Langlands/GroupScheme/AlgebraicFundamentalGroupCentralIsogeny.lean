import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusGeometry
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof

/-! # Central isogenies induce injections on algebraic fundamental groups -/

noncomputable section
universe u

namespace Langlands.GroupScheme.AlgebraicFundamentalGroup

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

/-- A central isogeny embeds the algebraic fundamental group of the source in that of
its target. The map of torus lattices is injective and identifies the coroot images. -/
theorem fundamentalGroupMap_injective_of_isCentralIsogeny
    (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (H G : GroupScheme (Spec (CommRingCat.of k)))
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G)
    (p : H ⟶ G) (hp : IsCentralIsogeny p) :
    Function.Injective (fundamentalGroupMap k E H G hH hG p) := by
  let a := chosenChoice k H hH
  let d := chosenChoice k G hG
  obtain ⟨b, e, he⟩ := a.exists_torusFactorization d p
  let B := CommGroupScheme.baseChange (algebraBaseMap k E)
  have hfac : a.IsTorusFactorization E b p (B.map e) := by
    change (GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap k E)).map p =
      (GroupScheme.baseChange (algebraBaseMap k E)).map (CommGroupScheme.groupHom e) ≫
        (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have hfin : IsFinite (CommGroupScheme.groupHom (B.map e)).hom.hom.left := by
    have := hp.isFinite
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap k E) (CommGroupScheme.groupHom e)).flip
      (isFinite_torusRestriction a.isMaximal.2.1 b.isMaximal.2.1 p e he)
  have hinj := cocharacterMapInt_injective_of_isFinite (B.map e)
  -- The kernel gives the full fppf quotient used in the cover comparison.
  let Z : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { kernel p with comm := hp.isCentral_kernelι.isCommMonObj }
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι p)) p :=
    ⟨hp.flat, hp.surjective, hp.locallyOfFinitePresentation, rfl⟩
  obtain ⟨ψ, hψ⟩ := CentralTorus.exists_coverIso (Z := Z) (i := kernelι p)
    (b := a) (c := b) hH hG hq hp.isCentral_kernelι
  obtain ⟨φ, hφ⟩ := CentralTorus.exists_scTorusIso ψ hψ he
  -- Test a kernel class in the presentation that contains the image of the source torus.
  change Function.Injective (a.mapTo E d p)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨ν, rfl⟩ := (a.corootImage E).mkQ_surjective x
  have hm := (algebraicFundamentalGroupMap k E H G hH hG a d p).2.1.2 b _ hfac ν
  have hc := ((algebraicFundamentalGroupComparison k E G hG).1 b d).2.2.1.1
  have hz : b.projection E (ν ≫ B.map e) = 0 := hc (hm.symm.trans (hx.trans (map_zero _).symm))
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero (b.corootImage E)).mp hz
  -- Pull the coroot witness back through the isomorphism of the preimage tori.
  obtain ⟨s, rfl⟩ := (cocharacterLattice.congr (B.mapIso φ)).surjective t
  apply (Submodule.Quotient.mk_eq_zero (a.corootImage E)).mpr
  refine ⟨s, hinj ?_⟩
  change (s ≫ B.map a.scToTorus) ≫ B.map e = ν ≫ B.map e
  change (s ≫ B.map φ.hom) ≫ B.map b.scToTorus = ν ≫ B.map e at ht
  rw [Category.assoc, ← Functor.map_comp, ← hφ, Functor.map_comp, ← Category.assoc]
  exact ht

end Langlands.GroupScheme.AlgebraicFundamentalGroup
