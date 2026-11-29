import Langlands.GroupScheme.Derived.SemisimpleReflectionReduction
import Langlands.GroupScheme.Rational.StandardParabolicClassificationProof
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # The proper Cartan face of a split-line centralizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cocharacter_ne_zero_of_closed {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (hχ : IsClosedSubgroup χ) :
    χ ≠ 0 := by
  intro hz
  let : Mono χ.hom.hom.left := hχ.mono
  let : Mono χ.hom.hom := Over.mono_of_mono_left _
  let : Mono χ := (Grp.forget _).mono_of_mono_map (f := χ) ‹Mono χ.hom.hom›
  have h : (𝟙 (Gm (Spec (CommRingCat.of k))).toGrp) = 0 :=
    (cancel_mono χ).mp (by rw [hz, Category.id_comp, Limits.zero_comp])
  have he := congrArg (fun f : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ _ =>
    gmEndEquiv k (Additive.ofMul f)) h
  change gmEndEquiv k (𝟙 (Gm (Spec (CommRingCat.of k)))) = gmEndEquiv k 0 at he
  rw [gmEndEquiv_id, (gmEndEquiv k).map_zero] at he
  exact one_ne_zero he

/-- The centralizer of a closed split line has a split maximal torus. Its
derived group is simply connected and has a split pinning on a proper
subdiagram of any supplied split pinning of the ambient group. -/
def SplitLineCentralizerCartanFaceStatement : Prop :=
  ∀ (k : Type u) [Field k] (G C D : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
    (p : SplitPinning G), IsSimplyConnected G →
    ∀ (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G), IsClosedSubgroup χ →
    ∀ (j : C ⟶ G), (torusCentralizer χ).IsRepresentedBy j →
    ∀ (i : D ⟶ C), IsDerivedSubgroup i →
    IsConnectedReductive C ∧ HasSplitMaximalTorus C ∧ IsSimplyConnected D ∧
      ∃ (q : SplitPinning D) (e : q.base.support ↪ p.base.support),
        (∀ a b, q.rootDatum.pairing a.val b.val = p.rootDatum.pairing (e a).val (e b).val) ∧
        ¬ Function.Surjective e

theorem splitLineCentralizerCartanFace : SplitLineCentralizerCartanFaceStatement.{u} := by
  classical
  intro k _ G C D _ _ _ _ p hsc χ hχ j hj i hi
  let P := p.rootDatum
  have hG := p.isConnectedReductive
  let ht := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  obtain ⟨g, ν, hconj, hpar⟩ := exists_innerIso_comp_eq_dominant_cocharacter
    hG ht p.isGenericCocharacter_positiveCocharacter χ
  have hn (a : p.base.support) : 0 ≤ P.root' a.val ν := by
    have ha : P.root a.val ∈ relativeRoots p.inclusion := by
      change P.root a.val ∈ roots p.inclusion
      rw [← p.isRootDatum.2.1]
      exact Set.mem_range_self a.val
    change 0 ≤ P.toLinearMap (P.root a.val) ν
    rw [p.isRootDatum.1]
    exact (relativeRootSignInclusions k G hG p.torus p.inclusion ht p.positiveCocharacter ν).1.mp
      hpar (P.root a.val) ha
      ((p.latticePairing_root_positiveCocharacter_pos_iff a.val).mpr
        (p.base.isPos_of_mem_support a.property)).le
  let e := G.innerIso g
  let j' := j ≫ e.hom
  let ψ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hjc := isSplitTorus_gm.isClosedSubgroup_torusCentralizer χ hj
  have hjc' := hjc.comp_iso e
  let : Mono j'.hom.hom.left := hjc'.mono
  have hrange : SubgroupFunctor.range j' = Dynamic.centralizer ψ := by
    rw [show j' = j ≫ e.hom from rfl, SubgroupFunctor.range_comp_iso j e, hj.2,
      torusCentralizer_gm_eq_dynamicCentralizer, Dynamic.centralizer_eq_comap_of_iso χ e,
      ← SubgroupFunctor.comap_comp, Iso.inv_hom_id, SubgroupFunctor.comap_id]
    exact congrArg Dynamic.centralizer hconj
  have hj' : (Dynamic.centralizer ψ).IsRepresentedBy j' :=
    ⟨Over.mono_of_mono_left _, hrange⟩
  obtain ⟨⟨q⟩, hD⟩ := p.standardLeviDerivedPinning ν hn j' hj' i hi
  have hjT : (torusCentralizer ψ).IsRepresentedBy j' :=
    (torusCentralizer_gm_eq_dynamicCentralizer ψ).symm ▸ hj'
  have ht' := range_le_torusCentralizer_of_factor ψ p.inclusion (CommGroupScheme.groupHom ν) rfl
  let t := hjT.liftOfLE p.inclusion ht'
  have hcomp : t ≫ j' = p.inclusion := hjT.liftOfLE_comp _ _
  have htmax := IsMaximalTorus.of_comp hjc' (hcomp.symm ▸ p.isMaximalTorus)
  have hC := splitTorusCentralizerReductive k G hG (Gm _) χ isSplitTorus_gm C j hj
  let v : q.pinning.base.support ↪ p.base.support :=
    q.vertices.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨hC, ⟨p.torus, t, p.isSplitTorus, htmax⟩, hD hsc, q.pinning, v,
    q.cartan_eq, fun hv => ?_⟩
  have hzero (a : p.base.support) : P.root' a.val ν = 0 := by
    obtain ⟨b, rfl⟩ := hv a
    exact (q.vertices b).property
  have hclosure (x : characterLattice p.torus)
      (hx : x ∈ AddSubmonoid.closure (P.root '' (p.base.support : Set p.rootIndex))) :
      P.toLinearMap x ν = 0 := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact hzero ⟨a, ha⟩
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  have hνzero := hsc.isSemisimple.cocharacter_eq_zero_of_annihilates_relativeRoots
    p.isSplitTorus p.isMaximalTorus.2.1 ν (fun α hα => by
      change α ∈ roots p.inclusion at hα
      rw [← p.isRootDatum.2.1] at hα
      obtain ⟨a, rfl⟩ := hα
      rw [← p.isRootDatum.1]
      rcases p.base.root_mem_or_neg_mem a with ha | ha
      · exact hclosure _ ha
      · simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using hclosure _ ha)
  apply cocharacter_ne_zero_of_closed hχ
  calc
    χ = (χ ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    _ = (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ e.inv := by
      rw [show χ ≫ e.hom = _ from hconj]
    _ = 0 := by
      rw [hνzero]
      change ((0 : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ p.torus.toGrp) ≫
        p.inclusion) ≫ e.inv = 0
      simp

end Langlands.GroupScheme
