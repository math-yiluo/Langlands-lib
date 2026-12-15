import Langlands.Global.HermitianColumnChange

/-! # Compact reduction to columns with standard Gram matrix -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

section Compact
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
  [TopologicalSpace D] [IsTopologicalRing D] (τ : AlgebraInvolution R D)

private theorem compact_column_operations (hτ : Continuous τ) (h : R)
    {U T : Set (D × D)} (hU : IsCompact U) (hT : IsCompact T) :
    ∃ V : Set (D × D), IsCompact V ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ a ∈ T, ∀ b ∈ T,
      combineColumns x y a ∈ V ∧ correctColumn τ h (combineColumns x y a) (combineColumns x y b) ∈ V := by
  let f : (D × D) × (D × D) × (D × D) → D × D := fun p => combineColumns p.1 p.2.1 p.2.2
  have hf : Continuous f := by unfold f combineColumns columnRight; fun_prop
  let W := f '' (U ×ˢ U ×ˢ T)
  have hW : IsCompact W := (hU.prod (hU.prod hT)).image hf
  let g : (D × D) × (D × D) → D × D := fun p => correctColumn τ h p.1 p.2
  have hg : Continuous g := by
    have hp : Continuous (fun p : (D × D) × (D × D) => h • skewColumnPair τ p.2 p.2) := by
      simp only [Algebra.smul_def]
      exact continuous_const.mul ((continuous_skewColumnPair τ hτ).comp
        (continuous_snd.prodMk continuous_snd))
    unfold g correctColumn columnRight
    exact continuous_snd.add ((continuous_fst.fst.mul hp).prodMk (continuous_fst.snd.mul hp))
  refine ⟨_,hW.union ((hW.prod hW).image hg),?_⟩
  intro x hx y hy a ha b hb
  have hw (c) (hc : c ∈ T) : combineColumns x y c ∈ W := ⟨(x,y,c),⟨hx,hy,hc⟩,rfl⟩
  exact ⟨Or.inl (hw a ha),Or.inr ⟨(_, _),⟨hw a ha,hw b hb⟩,rfl⟩⟩

end Compact

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

section Extend
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => R ⊗[ℚ] B

private def extendColumn (x : B × B) : D × D := (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2)

private theorem extend_combine (x y a : B × B) :
    extendColumn R (combineColumns x y a) =
      combineColumns (extendColumn R x) (extendColumn R y) (extendColumn R a) := by
  simp [extendColumn,combineColumns,columnRight,TensorProduct.tmul_add,
    Algebra.TensorProduct.tmul_mul_tmul]

private theorem extend_correct (x y : B × B) :
    extendColumn R (correctColumn σ (2 : ℚ)⁻¹ x y) =
      correctColumn (σ.baseChange R) (algebraMap ℚ R (2 : ℚ)⁻¹) (extendColumn R x) (extendColumn R y) := by
  have he : skewColumnPair (σ.baseChange R) (extendColumn R y) (extendColumn R y) =
      (1 : R) ⊗ₜ[ℚ] skewColumnPair σ y y := skewColumnPair_baseChange σ R y y
  rw [correctColumn,correctColumn,he,algebraMap_smul,← TensorProduct.tmul_smul]
  simp [extendColumn,columnRight,TensorProduct.tmul_add,Algebra.TensorProduct.tmul_mul_tmul]

end Extend

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
section Normed
variable [Module.Finite ℚ B]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

omit [Module.Finite ℚ B] in
private theorem deformation_right (t : ℝ) (z : A) (x : A × A) (a : A) :
    columnDeformation t z (columnRight x a) = columnRight (columnDeformation t z x) a := by
  simp [columnDeformation,columnRight,add_mul,mul_assoc]

omit [Module.Finite ℚ B] in
private theorem scaled_combine (t : ℝ) (z : A) (s : ℝ) (x y a b : B × B)
    (hs : s = 1 ∨ (a.2 = 0 ∧ b.1 = 0)) :
    let u := s • deformedColumn t z x
    let v := s⁻¹ • deformedColumn t z y
    s • deformedColumn t z (combineColumns x y a) = combineColumns u v (columnAtReal a) ∧
    s⁻¹ • deformedColumn t z (combineColumns x y b) = combineColumns u v (columnAtReal b) := by
  have he (c : B × B) : deformedColumn t z (combineColumns x y c) =
      combineColumns (deformedColumn t z x) (deformedColumn t z y) (columnAtReal c) := by
    unfold deformedColumn
    rw [show columnAtReal (combineColumns x y c) = _ from extend_combine ℝ x y c]
    rw [combineColumns, map_add, deformation_right,deformation_right]
    rfl
  dsimp only
  rw [he,he]
  rcases hs with rfl | ⟨ha,hb⟩
  · simp
  · simp [combineColumns,columnRight,columnAtReal,ha,hb]

omit [Module.Finite ℚ B] in
private theorem scaled_correct {t : ℝ} (ht : 0 < t) {z : A} (hz : σ.baseChange ℝ z = z)
    {s : ℝ} (_hs : s ≠ 0) (x y : B × B) :
    s⁻¹ • deformedColumn t z (correctColumn σ (2 : ℚ)⁻¹ x y) =
      correctColumn (σ.baseChange ℝ) (algebraMap ℚ ℝ (2 : ℚ)⁻¹)
        (s • deformedColumn t z x) (s⁻¹ • deformedColumn t z y) := by
  have he (u v : A × A) (h : ℝ) :
      s⁻¹ • columnRight u (h • skewColumnPair (σ.baseChange ℝ) v v) =
      columnRight (s • u) (h • skewColumnPair (σ.baseChange ℝ) (s⁻¹ • v) (s⁻¹ • v)) := by
    rw [skewColumnPair_smul,smul_comm h]
    ext <;> simp only [columnRight,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,
      smul_mul_assoc, ← mul_smul] <;> field_simp
  unfold deformedColumn
  rw [show columnAtReal (correctColumn σ (2 : ℚ)⁻¹ x y) = _ from extend_correct σ ℝ x y]
  rw [correctColumn, map_add, deformation_right,smul_add,correctColumn,
    ← he, skewColumnPair_deformation σ ht hz]
  rfl

/-- Uniform compact bounds for rational columns with standard Gram matrix,
using reciprocal scaling after deformation at the real place. -/
def HasStandardColumnReduction : Prop :=
  ∃ (U : Set (A × A)) (K : Set (Bf × Bf)), IsCompact U ∧ IsCompact K ∧
    ∀ t : ℝ, 0 < t → ∀ z : A, σ.baseChange ℝ z = z →
      ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ StandardColumns σ x y ∧
        columnAtFinite x ∈ K ∧ columnAtFinite y ∈ K ∧
        s • deformedColumn t z x ∈ U ∧ s⁻¹ • deformedColumn t z y ∈ U

theorem hasStandardColumnReduction [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) :
    HasStandardColumnReduction σ := by
  obtain ⟨U,K,S,hU,hK,hS,h⟩ := hasFiniteColumnGram σ hdiv
  obtain ⟨T,hT,hc⟩ := exists_finite_column_changes σ hdiv hS
  obtain ⟨V,hV,hr⟩ := compact_column_operations (σ.baseChange ℝ)
    (σ.baseChange ℝ).linear.continuous_of_finiteDimensional (algebraMap ℚ ℝ (2 : ℚ)⁻¹)
    hU (hT.image columnAtReal).isCompact
  obtain ⟨L,hL,hf⟩ := compact_column_operations (σ.baseChange Af)
    (IsModuleTopology.continuous_of_linearMap (σ.baseChange Af).linear) (algebraMap ℚ Af (2 : ℚ)⁻¹)
    hK (hT.image columnAtFinite).isCompact
  refine ⟨V,L,hV,hL,?_⟩
  intro t ht z hz
  obtain ⟨s,x,y,hs,hi,hx,hy,hu,hv,hxx,hxy,hyy⟩ := h t ht z hz
  obtain ⟨a,ha,b,hb,h₀,h₁,hdiag⟩ := hc s x y hi hxx hxy hyy
  obtain ⟨hf₁,hf₂⟩ := hf _ hx _ hy _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  obtain ⟨hr₁,hr₂⟩ := hr _ hu _ hv _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  obtain ⟨he₁,he₂⟩ := scaled_combine t z s x y a b hdiag
  refine ⟨s,_,_,hs,standardColumns_correctColumn σ h₀ h₁,?_,?_,?_,?_⟩
  · change extendColumn Af (combineColumns x y a) ∈ L
    rw [extend_combine]
    exact hf₁
  · change extendColumn Af (correctColumn σ (2 : ℚ)⁻¹ (combineColumns x y a) (combineColumns x y b)) ∈ L
    rw [extend_correct,extend_combine,extend_combine]
    exact hf₂
  · rw [he₁]
    exact hr₁
  · rw [scaled_correct σ ht hz (by linarith : s ≠ 0),he₁,he₂]
    exact hr₂

end Normed
end Langlands.Global.WeilSiegel
