import Langlands.Endoscopy.Weighted.KostantCorrectionWords
import Langlands.Endoscopy.TransferFactor.SplittingProduct
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Comparison of the corrected representatives in two pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open LinearAlgebra.RootDatumEllipticDescent PositiveRootWord KostantTransition
open scoped CategoryTheory.MonObj Classical
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {K : Type u} {k : Type v} [Field K] [Field k]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (p : SplitPinning G) {q : SplitPinning H} {c : q.base.support → ℤ}
    (r : KostantRootMaps q c)

/-- A comparison at the level of points. It suffices to compare the simple
lifts and the individual coroot evaluations, over possibly different fields. -/
structure CorrectionMap (φ : K ≃+* k) where
  f : rationalPoints G →* Lie.AffinePoints H k
  e : p.rootIndex ≃ q.rootIndex
  simple : ∀ i, i ∈ p.base.support ↔ e i ∈ q.base.support
  pos : ∀ i, p.base.IsPos i ↔ q.base.IsPos (e i)
  reflection : ∀ i j, e (p.rootDatum.reflectionPerm i j) = q.rootDatum.reflectionPerm (e i) (e j)
  coroot : ∀ i t, f (rationalPoints.map p.inclusion (Splitting.corootValue p i t)) =
    cartanCoroot q (e i) (Units.map φ.toMonoidHom t) ≫ q.inclusion.hom.hom
  tits : ∀ a, f (p.titsNormalizerPoint a).val = r.simpleLift (e.subtypeEquiv simple a)

namespace CorrectionMap

variable {p r} {φ : K ≃+* k} (M : CorrectionMap p r φ)

/-- Comparison restricted to the simple indices. -/
def base : p.base.support ≃ q.base.support := M.e.subtypeEquiv M.simple

theorem word (l : List p.base.support) (i : p.rootIndex) :
    M.e ((simpleWord p l).val.indexEquiv i) =
      (simpleWord q (l.map M.base)).val.indexEquiv (M.e i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change M.e (p.rootDatum.reflectionPerm a ((simpleWord p l).val.indexEquiv i)) =
      q.rootDatum.reflectionPerm (M.e a) ((simpleWord q (l.map M.base)).val.indexEquiv (M.e i))
    rw [M.reflection, ih]

private theorem weyl_ext {x y : q.rootDatum.weylGroup}
    (h : ∀ i, x.val.indexEquiv i = y.val.indexEquiv i) : x = y := by
  let : q.rootDatum.IsReduced := q.isReduced
  apply inv_mul_eq_one.mp
  apply weyl_eq_one_of_mem_based q.base
  intro i
  change _ ↔ x.val.indexEquiv.symm (y.val.indexEquiv i) ∈ q.base.support
  rw [← h, Equiv.symm_apply_apply]

theorem word_eq (l m : List p.base.support) (h : simpleWord p l = simpleWord p m) :
    simpleWord q (l.map M.base) = simpleWord q (m.map M.base) := by
  apply weyl_ext
  intro j
  obtain ⟨i, rfl⟩ := M.e.surjective j
  rw [← M.word, ← M.word, h]

theorem reduced {v : q.rootDatum.weylGroup} {l : List q.base.support}
    (hl : IsReducedSimpleWord q v l) :
    IsReducedSimpleWord p (simpleWord p (l.map M.base.symm)) (l.map M.base.symm) := by
  refine ⟨rfl, fun m hm => ?_⟩
  have he := M.word_eq _ _ hm
  simp only [List.map_map, Equiv.self_comp_symm, List.map_id, hl.1] at he
  simpa using hl.2 _ he

open private KostantTransition.roots_eq from Langlands.Endoscopy.Weighted.KostantCorrectionWords

theorem roots (w : p.rootDatum.weylGroup) (v : q.rootDatum.weylGroup)
    (hw : ∀ i, M.e (w.val.indexEquiv i) = v.val.indexEquiv (M.e i)) :
    (correctionRoots p w).map M.e.toEmbedding = correctionRoots q v := by
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite q.rootIndex
  ext j
  obtain ⟨i, rfl⟩ := M.e.surjective j
  have he : v.val.indexEquiv.symm (M.e i) = M.e (w.val.indexEquiv.symm i) := by
    apply v.val.indexEquiv.injective
    rw [← hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [KostantTransition.roots_eq, KostantTransition.roots_eq,
    Finset.mem_map_equiv, Equiv.symm_apply_apply,
    mem_inversionRoots, mem_inversionRoots, he, M.pos, M.pos]

private theorem torusPart_eq_prod (A : p.rootIndex → Kˣ) (w : p.rootDatum.weylGroup) :
    Splitting.torusPart p A w = ∏ i ∈ correctionRoots p w, Splitting.corootValue p i (A i) := by
  let := Fintype.ofFinite p.rootIndex
  rw [KostantTransition.roots_eq, inversionRoots, Finset.prod_filter, Splitting.torusPart,
    finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [finprod_eq_if]
  rfl

variable (A : p.rootIndex → Kˣ) (z : RegularCartan q)
    (hA : ∀ i, Units.map φ.toMonoidHom (A i) = z.value (M.e i))

include hA in
theorem torus (w : p.rootDatum.weylGroup) (v : q.rootDatum.weylGroup)
    (hw : ∀ i, M.e (w.val.indexEquiv i) = v.val.indexEquiv (M.e i)) :
    M.f (rationalPoints.map p.inclusion (Splitting.torusPart p A w)) = cartanCorrection q z v := by
  rw [torusPart_eq_prod, cartanCorrection, ← M.roots w v hw, Finset.prod_map]
  induction correctionRoots p w using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one, map_one, MonObj.one_comp]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, M.coroot, hA, ih,
      MonObj.mul_comp]
    rfl

theorem word_product (l : List p.base.support) :
    M.f (l.map p.titsNormalizerPoint).prod.val = ((l.map M.base).map r.simpleLift).prod := by
  induction l with
  | nil => exact map_one M.f
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul, M.tits, ih]
    rfl

include hA in
/-- A reduced target word lifts to a Weyl element giving the same corrected
representative for every canonical section of the source. -/
theorem corrected (v : q.rootDatum.weylGroup) :
    ∃ (w : p.rootDatum.weylGroup) (l : List q.base.support), IsReducedSimpleWord q v l ∧
      (∀ i, M.e (w.val.indexEquiv i) = v.val.indexEquiv (M.e i)) ∧
      ∀ n, IsCanonicalTitsSection p n →
        M.f (Splitting.corrected p n A w) = r.correction z v l := by
  obtain ⟨l, hl⟩ := reduced_exists q v
  let m := l.map M.base.symm
  have hm : m.map M.base = l := by simp [m]
  have hw (i) : M.e ((simpleWord p m).val.indexEquiv i) = v.val.indexEquiv (M.e i) := by
    rw [M.word, hm, hl.1]
  refine ⟨_, l, hl, hw, fun n hn => ?_⟩
  have hn' : n (simpleWord p m) = (m.map p.titsNormalizerPoint).prod :=
    hn.2.1 m (M.reduced hl).2
  rw [Splitting.corrected, map_mul, M.torus A z hA _ _ hw, hn', M.word_product, hm]
  rfl

end CorrectionMap
end Langlands.Endoscopy.Weighted
