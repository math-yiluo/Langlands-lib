import Langlands.Geometry.Manifold.LinearLieGroup.CompactLift
import Langlands.Geometry.Manifold.LinearLieGroup.SemisimpleConjugationCoordinates

/-! # Integration of a Lie algebra map for a compact connected linear group -/

noncomputable section
open NormedSpace Set Filter Topology Langlands.LinearAlgebra
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.LinearLieGroup

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {K : Subgroup Aˣ} {q : LinearMap.BilinForm ℝ A} {d : A →ₗ[ℝ] B}
  {F : Aˣ → Bˣ}

/-- A function on ambient units realizes the Lie algebra map on subgroup exponentials. -/
def IsExponentialLift (K : Subgroup Aˣ) (d : A →ₗ[ℝ] B) (F : Aˣ → Bˣ) : Prop :=
  ∀ X ∈ lieAlgebra K, F (expUnit A X) = expUnit B (d X)

namespace IsExponentialLift

variable (hF : IsExponentialLift K d F) (hd : PreservesLieBracketOn K d)
  (hc : IsCompact (K : Set Aˣ)) (hq : IsInvariantPositiveForm K q)
  (hconn : IsConnected (K : Set Aˣ))
local notation "L" => lieSubmodule K hc.isClosed
local notation "H" => isExpLieAlgebra_of_isClosed K hc.isClosed

include hF hc hd hq hconn in
theorem conj (g : K) {X : A} (hX : X ∈ L) :
    F (expUnit A X * g.val * (expUnit A X)⁻¹) =
      expUnit B (d X) * F g.val * (expUnit B (d X))⁻¹ := by
  obtain ⟨Y, hY, he⟩ := subset_expUnit_image_of_isCompact hq le_rfl hc hconn g.property
  rw [← he, ← expUnit_conj, hF _ (conj_mem_lieSubmodule hc.isClosed
    (expUnit_mem_of_mem_lieSubmodule hc.isClosed hX) hY), hd.conj_exp hc hX hY,
    expUnit_conj, hF _ hY]

include hF hc hd hq hconn in
theorem mul_of_commute (g : K) {Y : A} (hY : Y ∈ L) (h : Commute (g.val : A) Y) :
    F (g.val * expUnit A Y) = F g.val * expUnit B (d Y) := by
  obtain ⟨X, hX, he⟩ := subset_expUnit_image_of_isCompact hq le_rfl hc hconn g.property
  rw [← he] at h ⊢
  obtain ⟨V, hV, heV, hdV⟩ := hd.exists_log_mul hc hq hX hY h
  rw [← heV, hF _ hV, hdV, hF _ hX]

variable (g : K)
local notation "D" => IsExpLieAlgebra.adjointDifference (H) g
local notation "P" => LinearMap.range D × LinearMap.ker D

include hc g hq in
theorem isCompl_adjointDifference : IsCompl (LinearMap.range D) (LinearMap.ker D) := by
  apply fixedSpaceBilinearSplitting ((H).adjoint g⁻¹) (q.restrict (L))
  · intro x y
    exact hq.conj _ (g⁻¹).property x y
  · constructor <;> intro x hx <;> by_contra hn <;>
      exact (hq.pos (x.val.val) (fun h => hn (Subtype.ext (Subtype.ext h)))).ne' (hx x)

include hF hc hd hq hconn in
theorem slice_value (v : P) :
    ↑(F g.val)⁻¹ * (F ((H).conjugationSlice g v).val : B) =
      exp (d (((H).adjoint g⁻¹ v.1.val).val)) * exp (d v.2.val.val) * exp (-d v.1.val.val) := by
  let X : L := v.1.val
  let Y : L := v.2.val
  have hy : (H).adjoint g⁻¹ Y = Y := sub_eq_zero.mp v.2.property
  have hy' : (↑g.val⁻¹ : A) * Y.val * ↑g.val = Y.val := by
    simpa only [IsExpLieAlgebra.adjoint_val, Subgroup.coe_inv, inv_inv] using
      congrArg Subtype.val hy
  have hgy : Commute (g.val : A) Y.val := by
    have he := congrArg (fun y : A => (g.val : A) * y) hy'
    change _ * _ = _ * _
    exact (by simpa only [← mul_assoc, Units.mul_inv, one_mul] using he.symm)
  have he : exp (d (((H).adjoint g⁻¹ X).val)) =
      (↑(F g.val)⁻¹ : B) * exp (d X.val) * ↑(F g.val) := by
    obtain ⟨Z, hZ, heZ⟩ := subset_expUnit_image_of_isCompact hq le_rfl hc hconn g.property
    rw [IsExpLieAlgebra.adjoint_val, Subgroup.coe_inv, ← heZ, hF _ hZ,
      show (expUnit A Z)⁻¹ = expUnit A (-Z) from Units.ext rfl,
      hd.conj_exp hc ((L).neg_mem hZ) X.property, map_neg]
    rw [show expUnit B (-d Z) = (expUnit B (d Z))⁻¹ from Units.ext rfl, inv_inv]
    exact congrArg Units.val (expUnit_conj _ _)
  rw [IsExpLieAlgebra.conjugationSlice, IsExpLieAlgebra.expG_neg, Subgroup.coe_mul,
    Subgroup.coe_mul, Subgroup.coe_inv]
  change _ * (F (expUnit A X.val * (g * (H).expG Y).val * (expUnit A X.val)⁻¹) : B) = _
  rw [hF.conj hd hc hq hconn _ X.property, Subgroup.coe_mul,
    show ((H).expG Y).val = expUnit A Y.val from rfl,
    hF.mul_of_commute hd hc hq hconn g Y.property hgy, he]
  simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv, mul_assoc, X, Y]

private theorem hasFDerivAt_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V W : E →L[ℝ] B) :
    HasFDerivAt (fun v => exp (U v) * exp (V v) * exp (W v)) (U + V + W) 0 := by
  have hd' (J : E →L[ℝ] B) : HasFDerivAt (fun v => exp (J v)) J 0 := by
    have he : HasFDerivAt (exp : B → B) (1 : B →L[ℝ] B) (J 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)
    exact (he.comp 0 J.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  refine (((hd' U).fun_mul' (hd' V)).fun_mul' (hd' W)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [exp_zero]
  abel

include hF hc hd hq hconn in
theorem hasFDerivAt_slice (hs : IsCompl (LinearMap.range D) (LinearMap.ker D)) :
    HasFDerivAt (fun v : P => ↑(F g.val)⁻¹ * (F ((H).conjugationSlice g v).val : B))
      ((d.toContinuousLinearMap.comp (L).subtypeL).comp
        (rangeKerSliceEquiv D hs).toContinuousLinearEquiv.toContinuousLinearMap) 0 := by
  let X : P →L[ℝ] L := (LinearMap.range D).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let Y : P →L[ℝ] L := (LinearMap.ker D).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let d' := d.toContinuousLinearMap.comp (L).subtypeL
  let U := d'.comp (((H).adjoint g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp X)
  let V := d'.comp Y
  let W := -(d'.comp X)
  simp_rw [hF.slice_value hd hc hq hconn g]
  refine (hasFDerivAt_triple (E := P) (B := B) U V W).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change d' ((H).adjoint g⁻¹ (X v)) + d' (Y v) + -d' (X v) = d' (rangeKerSliceEquiv D hs v)
  rw [rangeKerSliceEquiv_apply, map_add]
  change _ = d' ((H).adjoint g⁻¹ (X v) - X v) + d' (Y v)
  rw [map_sub]
  abel

omit [CompleteSpace B] in
private theorem hasFDerivAt_of_coordinates {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : E → V} (h0 : φ 0 = 0) (hs : ContDiffAt ℝ ∞ φ 0) {e : E ≃L[ℝ] V}
    (he : HasFDerivAt φ e.toContinuousLinearMap 0) {f : V → B} {J : V →L[ℝ] B}
    (hf : HasFDerivAt (f ∘ φ) (J.comp e.toContinuousLinearMap) 0) :
    HasFDerivAt f J 0 := by
  let u := hs.toOpenPartialHomeomorph _ he (by simp)
  have h0s : (0 : E) ∈ u.source := hs.mem_toOpenPartialHomeomorph_source he (by simp)
  have h0u : u 0 = 0 := h0
  have h0t : (0 : V) ∈ u.target := h0u ▸ u.map_source h0s
  have h0i : u.symm 0 = 0 := by rw [← h0u, u.left_inv h0s]
  have he' : HasFDerivAt u e.toContinuousLinearMap (u.symm 0) := by rw [h0i]; exact he
  have hf' : HasFDerivAt (f ∘ φ) (J.comp e.toContinuousLinearMap) (u.symm 0) := by
    rw [h0i]; exact hf
  refine ((hf'.comp 0 (u.hasFDerivAt_symm h0t he')).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · apply ContinuousLinearMap.ext
    intro v
    change J (e (e.symm v)) = J v
    rw [e.apply_symm_apply]
  · filter_upwards [u.open_target.mem_nhds h0t] with v hv
    exact congrArg f (u.right_inv hv).symm

include hF hc hd hq hconn in
theorem hasFDerivAt_chart :
    HasFDerivAt (fun v : L => ↑(F g.val)⁻¹ * (F (g * (H).expG v).val : B))
      (d.toContinuousLinearMap.comp (L).subtypeL) 0 := by
  have hs := isCompl_adjointDifference hc hq g
  obtain ⟨hs', he⟩ := (H).conjugationSlice_coordinates g hs
  refine hasFDerivAt_of_coordinates ?_ hs' he ?_
  · simp only [Function.comp_apply, IsExpLieAlgebra.conjugationSlice_zero,
      IsExpLieAlgebra.chart_self]
  refine (hF.hasFDerivAt_slice hd hc hq hconn g hs).congr_of_eventuallyEq ?_
  have hgs : g ∈ ((H).chart g).source := by
    change (((g⁻¹ * g : K) : Aˣ) : A) ∈ (H).nhdOne
    simpa only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] using (H).one_mem_nhdOne
  have hs0 : (H).conjugationSlice g 0 ∈ ((H).chart g).source := by simpa using hgs
  filter_upwards [((H).continuous_conjugationSlice g).continuousAt
    (((H).chart g).open_source.mem_nhds hs0)] with v hv
  exact congrArg (fun y : K => ↑(F g.val)⁻¹ * (F y.val : B)) (((H).chart g).left_inv hv)

include hF hc hd hq hconn in
theorem hasDerivAt_mul_exp (X : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (F (g * (H).expG (s • X)).val : B))
      ((F (g * (H).expG (t • X)).val : B) * d X.val) t := by
  let u := g * (H).expG (t • X)
  have hX : HasDerivAt (fun s : ℝ => (s - t) • X) X t := by
    simpa using ((hasDerivAt_id' t).sub_const t).smul_const X
  have ha := (hF.hasFDerivAt_chart hd hc hq hconn u).comp_hasDerivAt_of_eq t hX
    (by simp)
  have hb := ha.const_mul (F u.val : B)
  change HasDerivAt _ ((F u.val : B) * d X.val) _
  refine hb.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, Units.mul_inv_cancel_left, u, mul_assoc,
    ← IsExpLieAlgebra.expG_add_smul, add_sub_cancel]

include hF hc hd hq hconn in
theorem mul_exp (X : L) :
    F (g * (H).expG X).val = F g.val * expUnit B (d X.val) := by
  let f (s : ℝ) := (F (g * (H).expG (s • X)).val : B) * exp (s • -d X.val)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have h₁ := hF.hasDerivAt_mul_exp hd hc hq hconn g X s
    have h₂ := hasDerivAt_exp_smul_const' (-d X.val) s
    convert h₁.fun_mul h₂ using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 1 0
  apply eq_mul_of_mul_inv_eq
  apply Units.ext
  simpa only [f, one_smul, zero_smul, exp_zero, IsExpLieAlgebra.expG_zero,
    mul_one, Units.val_mul, coe_expUnit_inv] using he

include hF hc hd hq hconn in
theorem map_mul (k : K) : F (g * k).val = F g.val * F k.val := by
  obtain ⟨X, hX, he⟩ := subset_expUnit_image_of_isCompact hq le_rfl hc hconn k.property
  have hk : k = (H).expG ⟨X, hX⟩ := Subtype.ext he.symm
  rw [hk, hF.mul_exp hd hc hq hconn]
  exact congrArg (F g.val * ·) (hF X hX).symm

include hF hc hd hq hconn in
theorem continuous : Continuous (fun k : K => F k.val) := by
  rw [continuous_iff_continuousAt]
  intro k
  have hks : k ∈ ((H).chart k).source := by
    change (((k⁻¹ * k : K) : Aˣ) : A) ∈ (H).nhdOne
    simpa only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] using (H).one_mem_nhdOne
  have h : Continuous (fun X : L => F k.val * expUnit B (d X.val)) :=
    continuous_const.mul ((continuous_expUnit B).comp
      (d.continuous_of_finiteDimensional.comp continuous_subtype_val))
  refine (h.continuousAt.comp (((H).chart k).continuousAt hks)).congr ?_
  filter_upwards [((H).chart k).open_source.mem_nhds hks] with y hy
  exact (hF.mul_exp hd hc hq hconn k (((H).chart k) y)).symm.trans
    (congrArg (fun z : K => F z.val) (((H).chart k).left_inv hy))

end IsExponentialLift

/-- A Lie algebra map for a compact connected linear group integrates if it sends
periods on a maximal commutative subspace to periods. -/
theorem PreservesLieBracketOn.exists_continuous_hom (hd : PreservesLieBracketOn K d)
    (hc : IsCompact (K : Set Aˣ)) (hq : IsInvariantPositiveForm K q)
    (hconn : IsConnected (K : Set Aˣ))
    {T : Submodule ℝ A} (hT : IsMaximalCommutative (lieSubmodule K hc.isClosed) T)
    (hp : ∀ X ∈ T, expUnit A X = 1 → expUnit B (d X) = 1) :
    ∃ f : K →* Bˣ, Continuous f ∧
      ∀ X (hX : X ∈ lieSubmodule K hc.isClosed),
        f ⟨expUnit A X, expUnit_mem_of_mem_lieSubmodule hc.isClosed hX⟩ = expUnit B (d X) := by
  obtain ⟨F, hF⟩ := hd.exists_exp_lift hc hq hconn hT hp
  change IsExponentialLift K d F at hF
  have hmul := hF.map_mul hd hc hq hconn
  have hone : F (1 : K).val = 1 := by
    apply mul_left_cancel (a := F (1 : K).val)
    rw [← hmul, one_mul, mul_one]
  exact ⟨⟨⟨fun k => F k.val, hone⟩, hmul⟩, hF.continuous hd hc hq hconn, fun X hX => hF X hX⟩

end Langlands.LinearLieGroup
