import Langlands.Endoscopy.Weighted.LeadingDiscriminant

/-! # Lie discriminants before and after removing the leading toral term -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {D : BasedDatum} {R : Set D.I}

namespace LeadingPair

variable {K k : Type*} [Field K] [Field k] {P : GradedField K k}
    {Z₀ X₀ : ToralPoint D K} {r : ℚ} {Z : ToralPoint D k}
    (h : LeadingPair P R Z₀ X₀ r Z)

include h

theorem eval_remaining (i : D.I) (hi : i ∈ remainingRoots R Z) :
    (Z₀ + X₀) (D.datum.root i) = X₀ (D.datum.root i) := by
  rw [LinearMap.add_apply, (h.central i hi.1).mpr hi, zero_add]

theorem val_lost (i : D.I) (hi : i ∈ R \ remainingRoots R Z) :
    P.val ((Z₀ + X₀) (D.datum.root i)) = r := by
  obtain ⟨hm, he⟩ := h.leading.2 (D.datum.root i)
  have hv : P.val (Z₀ (D.datum.root i)) = r := by
    refine le_antisymm (le_of_not_gt fun hlt => hi.2 ⟨hi.1, ?_⟩) ((P.mem_piece _ _).mp hm)
    exact he.symm.trans ((P.ker_reduce r ⟨_, hm⟩).mpr hlt)
  rw [LinearMap.add_apply, P.val.map_add_eq_of_lt_left (hv.trans_lt (h.deeper (D.datum.root i))), hv]

theorem regular_add (i : D.I) (hi : i ∈ R) : (Z₀ + X₀) (D.datum.root i) ≠ 0 := by
  by_cases hs : i ∈ remainingRoots R Z
  · rw [h.eval_remaining i hs]
    exact h.regular i hs
  · exact P.val.ne_top_iff.mp ((h.val_lost i ⟨hi, hs⟩).trans_ne WithTop.coe_ne_top)

end LeadingPair

/-- Compute the determinant on the specified root set after scalar extension. -/
theorem InToralCoordinates.discriminant {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {a : Additive (lieKernel G F)} {X : ToralPoint D K}
    (h : InToralCoordinates R X G a) (hr : ∀ i ∈ R, X (D.datum.root i) ≠ 0) :
    algebraMap F K (lieDiscriminant F a) =
      ∏ i ∈ (Set.toFinite R).toFinset, X (D.datum.root i) := by
  let G' := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  let : IsAffineHom G'.X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  let : LocallyOfFiniteType G'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  obtain ⟨p, J, g, ξ, ht, ha⟩ := h
  have hp (j : p.rootIndex) : J.coordinates X (toralLinear K (p.rootDatum.root j)) ≠ 0 := by
    rw [← J.root, J.coordinates_apply]
    exact hr _ (J.index j).property
  rw [← GeometricLie.discriminant_extend G K a, ha, GeometricLie.discriminant_adjoint]
  refine (LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F K G)
    (toralVector p ξ)).trans ?_
  rw [GeometricLie.discriminant_toral G' p ht hp]
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite R
  change J.coordinates X (∏ j, toralLinear K (p.rootDatum.root j)) = _
  rw [map_prod, Finset.prod_subtype (p := (· ∈ R)) (Set.toFinite R).toFinset
    (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.prod_equiv J.index _ _ fun j => ?_
  rw [← J.root, J.coordinates_apply]

private theorem val_prod_const {K I : Type*} [Field K] (ν : AddValuation K (WithTop ℝ))
    (s : Finset I) (f : I → K) (t : ℝ) (h : ∀ i ∈ s, ν (f i) = t) :
    ν (∏ i ∈ s, f i) = ((t * s.card : ℝ) : WithTop ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ν.map_mul, h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), ← WithTop.coe_add,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm t]

private theorem val_prod_shift {K I : Type*} [Field K] [Finite I] (ν : AddValuation K (WithTop ℝ))
    {S T : Set I} (h : T ⊆ S) (f g : I → K) (t : ℝ)
    (hs : ∀ i ∈ T, f i = g i) (hl : ∀ i ∈ S \ T, ν (f i) = t) :
    ν (∏ i ∈ (Set.toFinite S).toFinset, f i) =
      ((t * (S \ T).ncard : ℝ) : WithTop ℝ) + ν (∏ i ∈ (Set.toFinite T).toFinset, g i) := by
  classical
  have hsub : (Set.toFinite T).toFinset ⊆ (Set.toFinite S).toFinset :=
    Set.Finite.toFinset_subset_toFinset.mpr h
  rw [← Finset.prod_sdiff hsub,
    ← Set.Finite.toFinset_sdiff (Set.toFinite S) (Set.toFinite T) (Set.toFinite _),
    ν.map_mul, Set.ncard_eq_toFinset_card (S \ T)]
  exact congrArg₂ (· + ·)
    (val_prod_const ν _ f t fun i hi => hl i ((Set.Finite.mem_toFinset _).mp hi))
    (congrArg ν (Finset.prod_congr rfl fun i hi => hs i ((Set.Finite.mem_toFinset _).mp hi)))

private theorem sqrt_abs_shift {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : FieldFrame k F) {a b : F} {d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
        (algebraMap F (SeparableClosure F) a) = (d : WithTop ℝ) +
      LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
        (algebraMap F (SeparableClosure F) b)) :
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a) =
      (Nat.card k : ℝ) ^ (-d / 2) * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F b) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, FML.ord F a = n := ⟨_, FML.ord_of_ne_zero F ha⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, FML.ord F b = m := ⟨_, FML.ord_of_ne_zero F hb⟩
  rw [LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hn,
    LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hm,
    ← WithTop.coe_add, WithTop.coe_inj] at h
  have hq : 0 < (Nat.card k : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hn,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hm, A.card,
    ← Real.rpow_intCast, ← Real.rpow_intCast, Int.cast_neg, Int.cast_neg,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le,
    ← Real.rpow_add hq, h]
  congr 1
  ring

/-- Each root that disappears at depth `r` contributes `r` to the difference
of the discriminant orders. -/
theorem leadingDiscriminant : LeadingDiscriminantStatement.{i,x,y,u,v} := by
  intro D k _ _ F _ _ _ _ A B P R Z₀ X₀ r Z h
  refine ⟨h.regular_add, h.val_lost, ?_⟩
  intro G H _ _ _ _ a b ha hb
  have hr (i : D.I) (hi : i ∈ R) : B.geometricPoint (Z₀ + X₀) (D.datum.root i) ≠ 0 :=
    (map_ne_zero B.tameField.val).mpr (h.regular_add i hi)
  have hs (i : D.I) (hi : i ∈ remainingRoots R Z) : B.geometricPoint X₀ (D.datum.root i) ≠ 0 :=
    (map_ne_zero B.tameField.val).mpr (h.regular i hi)
  have hx := ha.discriminant hr
  have hy := hb.discriminant hs
  rw [lieDiscriminantFactor, lieDiscriminantFactor, leadingMultiplier, neg_mul]
  refine sqrt_abs_shift A ?_ ?_ ?_
  · apply (map_ne_zero (algebraMap F (SeparableClosure F))).mp
    rw [hx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hr i ((Set.Finite.mem_toFinset _).mp hi)
  · apply (map_ne_zero (algebraMap F (SeparableClosure F))).mp
    rw [hy]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hs i ((Set.Finite.mem_toFinset _).mp hi)
  · rw [hx, hy]
    have hsub : remainingRoots R Z ⊆ R := fun _ hi => hi.1
    refine val_prod_shift _ hsub _ _ _ ?_ ?_
    · intro i hi
      exact congrArg B.tameField.val (h.eval_remaining i hi)
    · intro i hi
      exact (P.val_eq ((Z₀ + X₀) (D.datum.root i))).symm.trans
        (congrArg (WithTop.map fun t : ℚ => (t : ℝ)) (h.val_lost i hi))

end Langlands.Endoscopy.Weighted
