import Langlands.Global.HermitianFrameLine
import Langlands.Global.HermitianFrameRow
import Langlands.Global.AdelicCompactRepresentatives

/-! # Additive reduction in the isotropic stabilizer -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

/-- A common additive rational translate reduces a pair of algebra elements
into a fixed compact box. -/
def HasCompactAdditiveReduction (B : Type) [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] : Prop :=
  ∃ (U : Set (ℝ ⊗[ℚ] B)) (J : Set (Af ⊗[ℚ] B)), IsCompact U ∧ IsCompact J ∧
    ∀ (x : ℝ ⊗[ℚ] B) (y : Af ⊗[ℚ] B), ∃ z : B,
      x + 1 ⊗ₜ[ℚ] z ∈ U ∧ y + 1 ⊗ₜ[ℚ] z ∈ J

theorem hasCompactAdditiveReduction : HasCompactAdditiveReduction B := by
  obtain ⟨C,hC,h⟩ := exists_compact_sub_diagonal_mem ℚ
  let n := finrank ℚ (B × B × B)
  let b := finBasis ℚ (B × B × B)
  let F : (Fin n → Adeles ℚ) → RowVector ℚ n := fun x => Matrix.of fun _ j => x j
  have hf : Continuous F := continuous_matrix fun _ j => continuous_apply j
  have hc : IsCompact (univ.pi (fun _ : Fin n => C)) := isCompact_univ_pi fun _ => hC
  let D := (frameRow b).symm '' (F '' univ.pi (fun _ : Fin n => C))
  have hd : IsCompact D := (hc.image hf).image (frameRow b).symm.continuous
  refine ⟨_,_,hd.image (continuous_fst.fst),hd.image (continuous_snd.fst),?_⟩
  intro x y
  let z : Z := ((x,0,0),(y,0,0))
  choose t ht using fun j => h (frameRow b z 0 j)
  let w := b.equivFun.symm t
  have hw : z - frameDiagonal w ∈ D := by
    refine ⟨_,⟨fun j => frameRow b z 0 j - diagonal ℚ (t j),fun j _ => ht j,rfl⟩,?_⟩
    apply (frameRow b).injective
    rw [map_sub,frameRow_diagonal,ContinuousAddEquiv.apply_symm_apply]
    unfold w
    rw [LinearEquiv.apply_symm_apply]
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  refine ⟨-w.1,?_,?_⟩
  · rw [TensorProduct.tmul_neg,← sub_eq_add_neg]
    exact mem_image_of_mem _ hw
  · rw [TensorProduct.tmul_neg,← sub_eq_add_neg]
    exact mem_image_of_mem _ hw

local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af

omit [Module.Finite ℚ B] in
theorem exists_frameRadical_entry (x : B) : ∃ y : B, σ x * a * x + (y + σ y) = 0 := by
  refine ⟨-((2:ℚ)⁻¹ • (σ x * a * x)),?_⟩
  have ha : σ a = a := sub_eq_zero.mp a.property
  have he : σ (σ x * a * x) = σ x * a * x := by
    rw [σ.apply_mul,σ.apply_mul,ha,σ.apply_apply,mul_assoc]
  rw [map_neg,σ.apply_smul,he,← neg_add,← smul_add,← two_smul ℚ,inv_smul_smul₀ two_ne_zero,
    add_neg_cancel]

omit [Module.Finite ℚ B] in
private theorem reduce_skew (R : Type) [CommRing R] [Algebra ℚ R] (p q : R ⊗[ℚ] B)
    (hq : σ.baseChange R p * (1 ⊗ₜ[ℚ] (a:B)) * p + (q + σ.baseChange R q) = 0) (z : B) :
    (2:ℚ)⁻¹ • ((q + 1 ⊗ₜ[ℚ] z) - σ.baseChange R (q + 1 ⊗ₜ[ℚ] z) -
      σ.baseChange R p * (1 ⊗ₜ[ℚ] (a:B)) * p) = q + 1 ⊗ₜ[ℚ] ((2:ℚ)⁻¹ • (z - σ z)) := by
  rw [eq_neg_of_add_eq_zero_left hq, map_add,AlgebraInvolution.baseChange_tmul,
    TensorProduct.tmul_smul,TensorProduct.tmul_sub]
  conv_rhs => lhs; rw [← inv_smul_smul₀ (show (2:ℚ) ≠ 0 by norm_num) q,two_smul]
  rw [← smul_add]
  congr 1; abel

/-- For compactly bounded multipliers the first entries of the last
columns can be bounded by a common rational translation. -/
theorem compact_radical_first {U : Set A} {J : Set Bf} (hu : IsCompact U) (hj : IsCompact J) :
    ∃ (P : Set A) (L : Set Bf), IsCompact P ∧ IsCompact L ∧
    ∀ (u : Aˣ) (v : Bfˣ), u.val ∈ U → v.val ∈ J → ∀ (x : A) (y : Bf), ∃ z : B,
      u.val * (1 ⊗ₜ[ℚ] z) + x ∈ P ∧ v.val * (1 ⊗ₜ[ℚ] z) + y ∈ L := by
  obtain ⟨C,D,hc,hd,h⟩ := hasCompactAdditiveReduction (B := B)
  refine ⟨_,_,hu.mul hc,hj.mul hd,?_⟩
  intro u v h₁ h₂ x y
  obtain ⟨z,hx,hy⟩ := h ((↑u⁻¹ : A)*x) ((↑v⁻¹ : Bf)*y)
  refine ⟨z,⟨_,h₁,_,hx,?_⟩,⟨_,h₂,_,hy,?_⟩⟩ <;> dsimp only <;>
    rw [mul_add,← mul_assoc,Units.mul_inv,
    one_mul,add_comm]

/-- Once the first entries are bounded, a common rational skew translation
bounds the middle entries of the isotropic columns. -/
theorem compact_radical_middle {P : Set A} {L : Set Bf} (hp : IsCompact P) (hl : IsCompact L) :
    ∃ (Q : Set A) (M : Set Bf), IsCompact Q ∧ IsCompact M ∧
    ∀ (p q : A) (s t : Bf), p ∈ P → s ∈ L → S p * a₁ * p + (q + S q) = 0 →
      W s * a₂ * s + (t + W t) = 0 → ∃ z : B, σ z = -z ∧
      q + 1 ⊗ₜ[ℚ] z ∈ Q ∧ t + 1 ⊗ₜ[ℚ] z ∈ M := by
  obtain ⟨C,D,hc,hd,h⟩ := hasCompactAdditiveReduction (B := B)
  let F := fun x : A × A => (2:ℚ)⁻¹ • (x.1 - S x.1 - S x.2 * a₁ * x.2)
  let G := fun x : Bf × Bf => (2:ℚ)⁻¹ • (x.1 - W x.1 - W x.2 * a₂ * x.2)
  have hf : Continuous F := by
    have hs : Continuous (S).linear := IsModuleTopology.continuous_of_linearMap (S).linear
    unfold F; fun_prop
  have hg : Continuous G := by
    have hw : Continuous (W).linear := IsModuleTopology.continuous_of_linearMap (W).linear
    unfold G; fun_prop
  refine ⟨_,_,(hc.prod hp).image hf,(hd.prod hl).image hg,?_⟩
  intro p q s t h₁ h₂ hq ht
  obtain ⟨z,hz,hz'⟩ := h q t
  refine ⟨(2:ℚ)⁻¹ • (z - σ z),?_,⟨(_,p),⟨hz,h₁⟩,reduce_skew σ a ℝ p q hq z⟩,
    ⟨(_,s),⟨hz',h₂⟩,reduce_skew σ a Af s t ht z⟩⟩
  rw [σ.apply_smul,map_sub,σ.apply_apply,← neg_sub z,smul_neg]

end Langlands.Global.WeilSiegel
