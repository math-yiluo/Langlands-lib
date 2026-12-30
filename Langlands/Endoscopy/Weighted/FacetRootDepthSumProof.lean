import Langlands.Endoscopy.Weighted.FacetToralDetectionInputs
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof

/-! # The determinant bound for the sum of root depths -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard SubsystemMotion
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

namespace RootDepthSum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

private theorem sum_bound {J : Type*} (s : Finset J) (f : J → K) (c : WithTop ℝ)
    (h : ∀ j, c ≤ ν (f j)) : c ≤ ν (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_trans (le_min (h j) ih) (AddValuation.map_add _ _ _)

private theorem prod_bound {J : Type*} (s : Finset J) (f : J → K) (c : J → ℚ)
    (h : ∀ j, ((c j : ℝ) : WithTop ℝ) ≤ ν (f j)) :
    (((∑ j ∈ s, c j : ℚ) : ℝ) : WithTop ℝ) ≤ ν (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddValuation.map_mul,
      Rat.cast_add, WithTop.coe_add]
    exact add_le_add (h j) ih

/-- Entry bounds with a column shift and a row shift control the total shifts
when the determinant is one. -/
theorem compare {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J K)
    (f g : J → ℚ) (hdet : M.det = 1)
    (h : ∀ i j, (((f j - g i : ℚ) : ℝ) : WithTop ℝ) ≤ ν (M i j)) :
    ∑ j, f j ≤ ∑ i, g i := by
  have hb : ((((∑ j, f j) - ∑ i, g i : ℚ) : ℝ) : WithTop ℝ) ≤ ν M.det := by
    rw [Matrix.det_apply]
    apply sum_bound
    intro σ
    have e := prod_bound Finset.univ (fun j => M (σ j) j) (fun j => f j - g (σ j))
      (fun j => h (σ j) j)
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ g] at e
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simpa [hσ, Units.smul_def, AddValuation.map_neg] using e
  rw [hdet, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
    Rat.cast_nonpos, sub_nonpos] at hb
  exact hb

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} [Fintype R] {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Opposite roots cancel in the original apartment. -/
theorem total_zero (C : Chart R P) (v : ToralPoint D ℚ) :
    ∑ a : R, v (D.datum.root a) = 0 := by
  classical
  let p := C.p.toSplitPinning
  let := p.rootDatum.indexNeg
  let := Fintype.ofFinite p.rootIndex
  let f (j : p.rootIndex) := v (D.datum.root (C.L.index j))
  have hn (j : p.rootIndex) : f (-j) = -f j := by
    have e : D.datum.root (C.L.index (-j)) = -D.datum.root (C.L.index j) := by
      apply C.L.weight.injective
      rw [map_neg, C.L.root, C.L.root]
      exact show p.rootDatum.root (-j) = -p.rootDatum.root j by simp
    unfold f
    rw [e, map_neg]
  have e := Equiv.sum_comp (Equiv.neg p.rootIndex) f
  change ∑ j, f (-j) = ∑ j, f j at e
  simp only [hn, Finset.sum_neg_distrib] at e
  rw [← Equiv.sum_comp C.L.index (fun a => v (D.datum.root a))]
  change ∑ j, f j = 0
  linarith

omit [Fintype R] in
theorem det_adjoint (C : Chart R P) (z : GeometricLie.Points K C.G) :
    LinearMap.det (adjoint C.G K z) = 1 := by
  rw [← Lie.adjointDeterminantCharacter_val C.G (CommAlgCat.of F K) z,
    Lie.connectedReductiveAdjointDeterminant F C.G C.redG]
  erw [rationalCharacters.comp_zero, map_one, Units.val_one]

end RootDepthSum

open RootDepthSum in
/-- Containment of the pullback filtration in the coordinate bounds forces
a nonnegative sum of root offsets. -/
theorem facetRootDepthSum : FacetRootDepthSumStatement.{i,x,y,r,u} := by
  intro D R _ k _ _ F _ _ _ _ A B P C v z q hb
  classical
  let K := SeparableClosure F
  let J := Fin (Module.finrank ℤ D.X)
  let b : Module.Basis J ℤ D.X := Module.finBasis ℤ D.X
  let t : ToralPoint D K ≃ₗ[K] (J → K) := (b.constr K).symm
  let e : Additive (lieKernel C.G K) ≃ₗ[K] (J ⊕ R → K) :=
    (C.expand.symm.trans (t.prodCongr (LinearEquiv.refl K (R → K)))).trans
      (LinearEquiv.sumArrowLequivProdArrow J R K K).symm
  let w (p : R → ℚ) : J ⊕ R → ℚ := Sum.elim (fun _ => 0) p
  have he (p : R → ℚ) (d : ℚ) (Y : Additive (lieKernel C.G K)) :
      rootBound C p d Y ↔ ∀ i, (((d - w p i : ℚ) : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F K (e Y i) := by
    rw [rootBound, PositionDescent.toral_bound_iff b.span_eq]
    constructor
    · rintro ⟨ht, hr⟩ (j | a)
      · change (((d - 0 : ℚ) : ℝ) : WithTop ℝ) ≤
          LocalField.algebraicExtensionAddValuation F K ((C.expand.symm Y).1 (b j))
        rw [sub_zero]
        exact ht (b j) ⟨j, rfl⟩
      · exact hr a
    · intro h
      constructor
      · rintro _ ⟨j, rfl⟩
        have hj := h (Sum.inl j)
        rw [show w p (Sum.inl j) = 0 from rfl, sub_zero] at hj
        exact hj
      · exact fun a => h (Sum.inr a)
  let p (a : R) := v (D.datum.root a)
  let L := adjoint C.G K z⁻¹
  let M := LinearMap.toMatrix' (e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap)
  have hdet : M.det = 1 := by
    unfold M
    rw [LinearMap.det_toMatrix', LinearMap.det_conj]
    exact det_adjoint C z⁻¹
  have hm (i j : J ⊕ R) : (((w p j - w q i : ℚ) : ℝ) : WithTop ℝ) ≤
      LocalField.algebraicExtensionAddValuation F K (M i j) := by
    let X := e.symm (Pi.single j 1)
    have hx : C.splitBound v (w p j) X := by
      rw [splitBound_iff_rootBound (q := p) (fun _ => rfl), he]
      intro a
      unfold X
      rw [LinearEquiv.apply_symm_apply]
      by_cases ha : a = j
      · subst a
        simp
      · simp [ha]
    have hY := hb (w p j) (L X) (by
      unfold L
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    rw [he] at hY
    unfold M
    rw [LinearMap.toMatrix'_apply]
    exact hY i
  have h := compare M (w p) (w q) hdet hm
  simpa only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
    zero_add, p, total_zero C v] using h

end Langlands.Endoscopy.Weighted.Facet
