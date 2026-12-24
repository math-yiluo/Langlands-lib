import Langlands.Endoscopy.TransferFactor.SplittingProduct
import Langlands.Group.RootBaseCoxeter
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.GroupScheme.Rational.LinkedRootOppositePairs

/-! # Products in the canonical Tits section -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Group.RootBase

namespace Langlands.Endoscopy.TransferFactor

universe u

namespace TitsProduct

section Signs

variable {I M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  {P : RootPairing I ℤ M N} (b : P.Base)

private theorem pos_after_simple (w : P.weylGroup) (a : b.support) :
    b.IsPos (P.weylGroupToPerm (w * simple b a) a) ↔ ¬ b.IsPos (P.weylGroupToPerm w a) := by
  rw [map_mul, Equiv.Perm.mul_apply, simple, weylGroupToPerm_ofIdx,
    weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff]

private theorem inv_apply (w : P.weylGroup) (i : I) :
    P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w i) = i := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable [Finite I] [P.IsCrystallographic] [P.IsReduced]

private theorem crossing (w : P.weylGroup) (a : b.support) (i : I)
    (hp : b.IsPos (P.weylGroupToPerm w⁻¹ i))
    (hn : ¬ b.IsPos (P.weylGroupToPerm (w * simple b a)⁻¹ i)) :
    i = P.weylGroupToPerm w a := by
  rw [mul_inv_rev, simple, ofIdx_inv, map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx] at hn
  have he := eq_of_isPos_of_not_isPos_reflectionPerm b a.property hp hn
  rw [← he, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

variable {T : Type*} [CommMonoid T] (f : I → T)

/-- Signs indexed by the roots which are positive, negative, positive in the
three successive systems. -/
private def defect (u v : P.weylGroup) : T :=
  ∏ᶠ (i : I) (_ : b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm u⁻¹ i) ∧
    b.IsPos (P.weylGroupToPerm (u * v)⁻¹ i)), f i

omit [Finite I] [P.IsCrystallographic] [P.IsReduced] in
private theorem defect_one (u : P.weylGroup) : defect b f u 1 = 1 := by
  unfold defect
  apply finprod_eq_one_of_forall_eq_one
  intro i
  rw [mul_one, finprod_eq_if, ite_eq_right]
  exact fun h => h.2.1 h.2.2

/-- On extending the second word by a length-increasing letter, a factor
can only be gained. Its index is the image of the simple root after the step. -/
private theorem defect_step (u v : P.weylGroup) (a : b.support)
    (ha : b.IsPos (P.weylGroupToPerm v a)) :
    defect b f u (v * simple b a) = defect b f u v *
      (if b.IsPos (P.weylGroupToPerm (u * v * simple b a) a) then
        f (P.weylGroupToPerm (u * v * simple b a) a) else 1) := by
  let j := P.weylGroupToPerm (u * v * simple b a) a
  have hsingle : (∏ᶠ i : I, ∏ᶠ _ : b.IsPos i ∧ i = j, f i) =
      if b.IsPos j then f j else 1 := by
    rw [finprod_eq_single _ j]
    · simp only [finprod_eq_if, and_true]
    · intro i hi
      simp [finprod_eq_if, hi]
  rw [← hsingle, defect, defect, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  apply finprod_congr
  intro i
  rw [← mul_assoc u v, finprod_eq_if, finprod_eq_if, finprod_eq_if]
  by_cases hij : i = j
  · subst i
    have hu : ¬ b.IsPos (P.weylGroupToPerm u⁻¹ j) := by
      dsimp only [j]
      rw [mul_assoc, map_mul _ u, Equiv.Perm.mul_apply, inv_apply, pos_after_simple]
      exact not_not.mpr ha
    have hw : ¬ b.IsPos (P.weylGroupToPerm (u * v)⁻¹ j) := by
      dsimp only [j]
      rw [map_mul _ (u * v), Equiv.Perm.mul_apply, inv_apply, simple, weylGroupToPerm_ofIdx,
        isPos_reflectionPerm_self_iff]
      exact not_not.mpr (RootPairing.Base.isPos_of_mem_support a.property)
    have hj : b.IsPos (P.weylGroupToPerm (u * v * simple b a)⁻¹ j) := by
      dsimp only [j]
      rw [inv_apply]
      exact RootPairing.Base.isPos_of_mem_support a.property
    simp only [hu, hw, hj]
    simp
  · rw [ite_eq_right (show ¬ (b.IsPos i ∧ i = j) from fun h => hij h.2), mul_one]
    by_cases hu : b.IsPos (P.weylGroupToPerm u⁻¹ i)
    · simp only [hu]
      simp
    have he : b.IsPos (P.weylGroupToPerm (u * v * simple b a)⁻¹ i) ↔
        b.IsPos (P.weylGroupToPerm (u * v)⁻¹ i) := by
      constructor
      · intro hp
        by_contra hn
        apply hij
        apply crossing b _ a i hp
        rwa [mul_assoc, simple, ofIdx_mul_self, mul_one]
      · intro hp
        by_contra hn
        have hi := crossing b _ a i hp hn
        apply hu
        rw [hi, map_mul, Equiv.Perm.mul_apply, inv_apply]
        exact ha
    simp only [he]

end Signs

section Pinned

open Splitting

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced

/-- The braid exponents can be computed on the character lattice for either
realization of the Weyl group. -/
private theorem braid :
    Langlands.Group.SatisfiesBraidRelations (simple p.base) p.titsNormalizerPoint := by
  intro a b
  let φ := (RootPairing.Equiv.weightHom p.rootDatum).comp p.rootDatum.weylGroup.subtype
  have hφ : Function.Injective φ :=
    (RootPairing.Equiv.weightHom_injective p.rootDatum).comp Subtype.val_injective
  have he : p.titsBraidExponent a b = orderOf (simple p.base a * simple p.base b) := by
    unfold SplitPinning.titsBraidExponent
    rw [← orderOf_injective (relativeWeylCharacterAction p.inclusion)
      (p.isSplitTorus.relativeWeylCharacterAction_injective p.inclusion),
      ← orderOf_injective φ hφ, map_mul, map_mul]
    simp only [SplitPinning.titsWeylProjection_titsNormalizerGenerator,
      relativeWeylCharacterAction_mk, SplitPinning.weylAction_titsNormalizerPoint]
    change _ = orderOf ((RootPairing.Equiv.reflection p.rootDatum a).weightEquiv *
      (RootPairing.Equiv.reflection p.rootDatum b).weightEquiv)
    rw [RootPairing.Equiv.reflection_weightEquiv, RootPairing.Equiv.reflection_weightEquiv]
  rw [← he]
  exact (titsBraid K G p a b).2

/-- Rank-one calculation of the square, using the linked pair of root maps. -/
private theorem square (a : p.base.support) :
    (p.titsNormalizerPoint a).val * (p.titsNormalizerPoint a).val =
      rationalPoints.map p.inclusion (corootValue p a (-1)) := by
  let x := p.normalizedSimpleRootParametrizations a
  have he : (p.titsNormalizerPoint a).val = x.linked.pinnedData.w 1 := by
    change x.reflectionRepresentative.point = x.linked.pinnedData.w 1
    rw [x.reflectionRepresentative_point,
      ← x.eq_oppositeFactorPair x.isOppositeFactorPair_unitPoint]
    simp only [Langlands.Algebra.RankOneRelation.Data.w, inv_one]
    change x.negPoint (-1) * x.unitPoint * x.negPoint (-1) =
      x.negPoint (-1) * x.linked.xpPoint 1 * x.negPoint (-1)
    rw [x.xpPoint_linked]
    rfl
  rw [he, Langlands.Algebra.RankOneRelation.Data.w_one_mul_self]
  exact p.cocharacterPoint_eq_map (p.rootDatum.coroot a) (-1)

private theorem section_exists :
    ∃ n : p.rootDatum.weylGroup → normalizerPoints p.inclusion,
      ∀ l : List p.base.support, l.length = len p.base (l.map (simple p.base)).prod →
        n (l.map (simple p.base)).prod = (l.map p.titsNormalizerPoint).prod := by
  choose L hL hlen using exists_list_length_eq p.base
  refine ⟨fun w => ((L w).map p.titsNormalizerPoint).prod, fun l hl => ?_⟩
  apply prod_map_eq_of_braid p.base (braid p) _ hl (hL _)
  rw [hL, hlen]

variable (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (hn : ∀ l : List p.base.support, l.length = len p.base (l.map (simple p.base)).prod →
      n (l.map (simple p.base)).prod = (l.map p.titsNormalizerPoint).prod)

include hn

private theorem action (w : p.rootDatum.weylGroup) :
    weylAction p.inclusion (n w) = w.val.weightEquiv := by
  obtain ⟨l, rfl, hl⟩ := exists_list_length_eq p.base w
  rw [hn l hl]
  clear hl
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one]
    exact LinearEquiv.toLinearMap_inj.mp rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, p.weylAction_titsNormalizerPoint, ih,
      List.map_cons, List.prod_cons]
    exact LinearEquiv.toLinearMap_inj.mp rfl

private theorem ascent (w : p.rootDatum.weylGroup) (a : p.base.support)
    (hp : p.base.IsPos (p.rootDatum.weylGroupToPerm w a)) :
    n (w * simple p.base a) = n w * p.titsNormalizerPoint a := by
  obtain ⟨l, hprod, hl⟩ := exists_list_length_eq p.base w
  have hs : ((l ++ [a]).map (simple p.base)).prod = w * simple p.base a := by
    rw [List.map_append, List.prod_append, hprod, List.map_singleton, List.prod_singleton]
  have hlen : (l ++ [a]).length = len p.base ((l ++ [a]).map (simple p.base)).prod := by
    rw [hs, simple, (len_mul_ofIdx p.base w a.property).1 hp]
    simp [hl]
  have he := hn (l ++ [a]) hlen
  rw [hs] at he
  rw [he, ← hprod, hn l (by rw [hprod, hl])]
  simp

/-- The correction for a descent is the square of the simple lift transported
by the representative of the shorter element. -/
private theorem step (w : p.rootDatum.weylGroup) (a : p.base.support) :
    (n w).val * (p.titsNormalizerPoint a).val =
      rationalPoints.map p.inclusion
        (if p.base.IsPos (p.rootDatum.weylGroupToPerm (w * simple p.base a) a) then
          corootValue p (p.rootDatum.weylGroupToPerm (w * simple p.base a) a) (-1) else 1) *
        (n (w * simple p.base a)).val := by
  by_cases h : p.base.IsPos (p.rootDatum.weylGroupToPerm (w * simple p.base a) a)
  · rw [ite_eq_left h]
    have he := ascent p n hn _ a h
    rw [mul_assoc, simple, ofIdx_mul_self, mul_one] at he
    rw [he, Subgroup.coe_mul, mul_assoc, square]
    let v := w * simple p.base a
    have hc := mul_inv_eq_iff_eq_mul.mp (p.conj_map_inclusion (n v) (corootValue p a (-1)))
    rw [corootValue_map p _ v (action p n hn v)] at hc
    exact hc
  · rw [ite_eq_right h, map_one, one_mul]
    rw [pos_after_simple] at h
    rw [ascent p n hn w a (not_not.mp h)]
    rfl

private theorem product (u v : p.rootDatum.weylGroup) :
    (n u).val * (n v).val =
      rationalPoints.map p.inclusion (defect p.base (fun i => corootValue p i (-1)) u v) *
        (n (u * v)).val := by
  obtain ⟨l, rfl, hlen⟩ := exists_list_length_eq p.base v
  induction l using List.reverseRecOn with
  | nil =>
    rw [hn [] hlen, List.map_nil, List.prod_nil, Subgroup.coe_one, mul_one,
      List.map_nil, List.prod_nil, defect_one, map_one, one_mul, mul_one]
  | append_singleton l a ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at hlen ⊢
    rw [List.length_append, List.length_singleton] at hlen
    let w := (l.map (simple p.base)).prod
    have hle : len p.base w ≤ l.length := len_le_length p.base l
    have hstep := len_mul_simple p.base w a
    change l.length + 1 = len p.base (w * simple p.base a) at hlen
    have hl : l.length = len p.base w := by omega
    have ha : p.base.IsPos (p.rootDatum.weylGroupToPerm w a) :=
      (len_lt_len_mul_simple_iff p.base w a).mp (by omega)
    rw [ascent p n hn _ a ha, Subgroup.coe_mul, ← mul_assoc, ih hl, mul_assoc,
      step p n hn, defect_step _ _ _ _ _ ha, map_mul (rationalPoints.map p.inclusion),
      mul_assoc u, mul_assoc]

end Pinned

end TitsProduct

open TitsProduct in
/-- Reduced words in the pinned lifts give a section with the coroot sign
product of Langlands and Shelstad, Lemma 2.1.A. -/
theorem canonicalTitsProduct : CanonicalTitsProductStatement.{u} := by
  intro K _ G _ p
  let : p.rootDatum.IsReduced := p.isReduced
  obtain ⟨n, hn⟩ := section_exists p
  refine ⟨n, ?_, ?_, product p n hn⟩
  · intro w
    obtain ⟨l, hprod, hl⟩ := exists_list_length_eq p.base w
    refine ⟨l, hprod, ?_⟩
    intro l' hprod'
    change (l'.map (simple p.base)).prod = w at hprod'
    rw [hl, ← hprod']
    exact len_le_length p.base l'
  · intro l hmin
    exact hn l ((minimal_iff p.base l).mp hmin)

end Langlands.Endoscopy.TransferFactor
