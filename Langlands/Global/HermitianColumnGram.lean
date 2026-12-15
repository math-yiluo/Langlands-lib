import Langlands.Global.HermitianShortColumns
import Langlands.Global.HermitianMiddleProjection

/-! # Finiteness of skew-Hermitian column pairings -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

section Pair
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (τ : AlgebraInvolution R D)

/-- The standard skew-Hermitian pairing of two columns. -/
def skewColumnPair (x y : D × D) : D := τ x.1 * y.2 - τ x.2 * y.1

theorem skewColumnPair_swap (x y : D × D) :
    τ (skewColumnPair τ x y) = -skewColumnPair τ y x := by
  simp [skewColumnPair, τ.apply_mul, τ.apply_apply]

theorem skewColumnPair_smul (r s : R) (x y : D × D) :
    skewColumnPair τ (r • x) (s • y) = (r*s) • skewColumnPair τ x y := by
  simp only [skewColumnPair, Prod.smul_fst, Prod.smul_snd, τ.apply_smul,
    smul_mul_assoc, mul_smul_comm, smul_sub, mul_smul, smul_comm s r]

theorem continuous_skewColumnPair [TopologicalSpace D] [IsTopologicalRing D]
    (hτ : Continuous τ) : Continuous (fun p : (D × D) × (D × D) => skewColumnPair τ p.1 p.2) :=
  ((hτ.comp continuous_fst.fst).mul continuous_snd.snd).sub
    ((hτ.comp continuous_fst.snd).mul continuous_snd.fst)

end Pair

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
variable (σ : AlgebraInvolution ℚ B)

/-- Rational column at all finite places. -/
def columnAtFinite (x : B × B) : Bf × Bf := (1 ⊗ₜ[ℚ] x.1, 1 ⊗ₜ[ℚ] x.2)

omit [Module.Finite ℚ B] in
theorem skewColumnPair_baseChange (R : Type) [CommRing R] [Algebra ℚ R] (x y : B × B) :
    skewColumnPair (σ.baseChange R) ((1 : R) ⊗ₜ[ℚ] x.1, (1 : R) ⊗ₜ[ℚ] x.2)
      ((1 : R) ⊗ₜ[ℚ] y.1, (1 : R) ⊗ₜ[ℚ] y.2) = (1 : R) ⊗ₜ[ℚ] skewColumnPair σ x y := by
  simp [skewColumnPair, AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.tmul_sub]

omit [Module.Finite ℚ B] in
theorem skewColumnPair_deformation {t : ℝ} (ht : 0 < t) {z : A} (hz : σ.baseChange ℝ z = z)
    (x y : A × A) :
    skewColumnPair (σ.baseChange ℝ) (columnDeformation t z x) (columnDeformation t z y) =
      skewColumnPair (σ.baseChange ℝ) x y := by
  simp only [columnDeformation, LinearMap.coe_mk, AddHom.coe_mk, skewColumnPair,
    AlgebraInvolution.apply_smul, AlgebraInvolution.apply_add, AlgebraInvolution.apply_mul, hz,
    smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ ht.ne', smul_inv_smul₀ ht.ne',
    smul_add, add_mul, mul_add, mul_assoc]
  abel

/-- Column in the deformed lattice at the real place. -/
def deformedColumn (t : ℝ) (z : A) (x : B × B) : A × A :=
  columnDeformation t z (columnAtReal x)

omit [Module.Finite ℚ B] in
theorem skewColumnPair_deformedColumn {t : ℝ} (ht : 0 < t) {z : A} (hz : σ.baseChange ℝ z = z)
    (x y : B × B) :
    skewColumnPair (σ.baseChange ℝ) (deformedColumn t z x) (deformedColumn t z y) =
      (1 : ℝ) ⊗ₜ[ℚ] skewColumnPair σ x y := by
  rw [deformedColumn,deformedColumn,skewColumnPair_deformation σ ht hz]
  exact skewColumnPair_baseChange σ ℝ x y

private theorem compact_finite_columns {ι : Type} [Fintype ι] (b : Basis ι ℚ B) :
    ∃ K : Set (Bf × Bf), IsCompact K ∧ ∀ x ∈ columnLattice b, columnAtFinite x ∈ K := by
  obtain ⟨H,hH,_,hb⟩ := exists_compact_open_frame_subgroup
    (finite_range (fun i => (1 : Af) ⊗ₜ[ℚ] b i)).isCompact
  have h (x : B) (hx : x ∈ Submodule.span ℤ (range b)) : (1 : Af) ⊗ₜ[ℚ] x ∈ H := by
    let f := (TensorProduct.mk ℚ Af B (1 : Af)).toAddMonoidHom
    exact (show Submodule.span ℤ (range b) ≤ (H.comap f).toIntSubmodule by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hb (mem_range_self i)) hx
  exact ⟨_,hH.prod hH,fun x hx => ⟨h _ hx.1,h _ hx.2⟩⟩

/-- Values of the rational skew-Hermitian pairing with a prescribed adelic bound. -/
def columnPairValues (U : Set (A × A)) (K : Set (Bf × Bf)) : Set B :=
  {a | (1 : ℝ) ⊗ₜ[ℚ] a ∈ (fun p => skewColumnPair (σ.baseChange ℝ) p.1 p.2) '' (U ×ˢ U) ∧
       (1 : Af) ⊗ₜ[ℚ] a ∈ (fun p => skewColumnPair (σ.baseChange Af) p.1 p.2) '' (K ×ˢ K)}

theorem finite_columnPairValues {U : Set (A × A)} {K : Set (Bf × Bf)}
    (hU : IsCompact U) (hK : IsCompact K) : (columnPairValues σ U K).Finite := by
  have hr := continuous_skewColumnPair (σ.baseChange ℝ)
    (σ.baseChange ℝ).linear.continuous_of_finiteDimensional
  have hf := continuous_skewColumnPair (σ.baseChange Af)
    (IsModuleTopology.continuous_of_linearMap (σ.baseChange Af).linear)
  exact finite_rational_levels ((hU.prod hU).image hr) ((hK.prod hK).image hf)

omit [Module.Finite ℚ B] in
theorem mem_columnPairValues {U : Set (A × A)} {K : Set (Bf × Bf)}
    {t : ℝ} (ht : 0 < t) {z : A} (hz : σ.baseChange ℝ z = z) {x y : B × B}
    (hx : columnAtFinite x ∈ K) (hy : columnAtFinite y ∈ K)
    {r : ℝ} (hr : r ≠ 0) (hu : r • deformedColumn t z x ∈ U)
    (hv : r⁻¹ • deformedColumn t z y ∈ U) : skewColumnPair σ x y ∈ columnPairValues σ U K := by
  refine ⟨⟨(_, _), ⟨hu,hv⟩, ?_⟩, ⟨(_, _), ⟨hx,hy⟩, skewColumnPair_baseChange σ Af x y⟩⟩
  dsimp only
  rw [skewColumnPair_smul, mul_inv_cancel₀ hr, one_smul, skewColumnPair_deformedColumn σ ht hz]

/-- If the self-pairing is nonzero and belongs to a finite set, a compact
bound for the scaled first column controls the scale itself. -/
private theorem bounded_column_scale {U : Set (A × A)} {S : Set B}
    (hU : IsCompact U) (hS : S.Finite) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 0 < t → ∀ z : A, σ.baseChange ℝ z = z →
      ∀ s : ℝ, 1 ≤ s → ∀ x : B × B, s • deformedColumn t z x ∈ U →
        skewColumnPair σ x x ∈ S → skewColumnPair σ x x ≠ 0 → s ≤ D := by
  let F : (A × A) × (A × A) → A := fun p => skewColumnPair (σ.baseChange ℝ) p.1 p.2
  have hr : Continuous F := continuous_skewColumnPair (σ.baseChange ℝ)
    (σ.baseChange ℝ).linear.continuous_of_finiteDimensional
  let T := (fun a : B => ‖(1 : ℝ) ⊗ₜ[ℚ] a‖) '' S
  have hT : T.Finite := hS.image _
  have hc : IsCompact (⋃ d ∈ T, (fun a : A => ‖a‖ / d) '' (F '' (U ×ˢ U))) :=
    hT.isCompact_biUnion (fun d _ => ((hU.prod hU).image hr).image (continuous_norm.div_const d))
  obtain ⟨D,hD⟩ := hc.bddAbove
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro t ht z hz s hs x hx ha hne
  have he : ‖(1 : ℝ) ⊗ₜ[ℚ] skewColumnPair σ x x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact (map_ne_zero_iff (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
      (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective)).mpr hne
  refine le_trans (show s ≤ s*s by nlinarith) (le_trans (hD ?_) (le_max_right _ _))
  refine mem_biUnion ⟨_,ha,rfl⟩ ⟨_, ⟨(_, _), ⟨hx,hx⟩,rfl⟩, ?_⟩
  dsimp only [F]
  rw [skewColumnPair_smul, skewColumnPair_deformedColumn σ ht hz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_self_nonneg _), mul_div_cancel_right₀ _ he]

/-- Short independent columns with a finite set of possible self and mixed pairings.
A first column of nonzero self-pairing permits the scale to be taken equal to one. -/
def HasFiniteColumnGram : Prop :=
  ∃ (U : Set (A × A)) (K : Set (Bf × Bf)) (S : Set B), IsCompact U ∧ IsCompact K ∧ S.Finite ∧
    ∀ t : ℝ, 0 < t → ∀ z : A, σ.baseChange ℝ z = z →
      ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ IndependentColumns x y ∧
        columnAtFinite x ∈ K ∧ columnAtFinite y ∈ K ∧
        s • deformedColumn t z x ∈ U ∧ s⁻¹ • deformedColumn t z y ∈ U ∧
        skewColumnPair σ x x ∈ S ∧ skewColumnPair σ x y ∈ S ∧
        (skewColumnPair σ x x ≠ 0 → s = 1 ∧ skewColumnPair σ y y ∈ S)

theorem hasFiniteColumnGram [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) :
    HasFiniteColumnGram σ := by
  let b := finBasis ℚ B
  obtain ⟨K,hK,hf⟩ := compact_finite_columns b
  obtain ⟨C,hC,h⟩ := exists_short_columns hdiv b
  let U := Metric.closedBall (0 : A × A) C
  have hU : IsCompact U := isCompact_closedBall _ _
  obtain ⟨D,hD,hd⟩ := bounded_column_scale σ hU (finite_columnPairValues σ hU hK)
  let V := Metric.closedBall (0 : A × A) (D * C)
  have hV : IsCompact V := isCompact_closedBall _ _
  have hc : 0 ≤ C := by linarith
  have huv : U ⊆ V := Metric.closedBall_subset_closedBall (le_mul_of_one_le_left hc hD)
  refine ⟨V,K,_,hV,hK,(finite_columnPairValues σ hU hK).union (finite_columnPairValues σ hV hK),?_⟩
  intro t ht z hz
  obtain ⟨s,x,y,hs,hx,hy,hi,hu,hv⟩ := h t ht z
  have hs' : 0 < s := by linarith
  have hx' := hf x hx
  have hy' := hf y hy
  have hu' : s • deformedColumn t z x ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs']
    exact hu
  have hux : deformedColumn t z x ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) hs).trans hu
  have hv' : s⁻¹ • deformedColumn t z y ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs'),
      inv_mul_le_iff₀ hs']
    exact hv
  have ha := mem_columnPairValues σ ht hz hx' hx' one_ne_zero
    (show (1 : ℝ) • deformedColumn t z x ∈ U by simpa) (by simpa)
  have hab := mem_columnPairValues σ ht hz hx' hy' hs'.ne' hu' hv'
  by_cases h₀ : skewColumnPair σ x x = 0
  · exact ⟨s,x,y,hs,hi,hx',hy',huv hu',huv hv',Or.inl ha,Or.inl hab,fun hne => (hne h₀).elim⟩
  have hd' := hd t ht z hz s hs x hu' ha h₀
  have hvy : deformedColumn t z y ∈ V := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv.trans (mul_le_mul_of_nonneg_right hd' hc)
  have hb := mem_columnPairValues σ ht hz hy' hy' one_ne_zero
    (show (1 : ℝ) • deformedColumn t z y ∈ V by simpa) (by simpa)
  exact ⟨1,x,y,le_rfl,hi,hx',hy',by simpa using huv hux,by simpa using hvy,
    Or.inl ha,Or.inl hab,fun _ => ⟨rfl,Or.inr hb⟩⟩

end Langlands.Global.WeilSiegel
