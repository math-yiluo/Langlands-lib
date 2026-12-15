import Langlands.Global.HermitianPhaseReduction

/-! # Rational words acting on doubled Hermitian frames -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
open Langlands.Algebra

variable (σ : AlgebraInvolution ℚ B) [IsSimpleRing B] {r : ℕ}
    (c : Basis (Fin r) ℚ (rationalLevels σ))

theorem rationalModulationParameter_traceDual (t : rationalLevels σ) :
    rationalModulationParameter σ c (regularTraceDual ℚ B (t : B)) = t := by
  have he (i) : regularTraceDual ℚ B (t : B) (traceLevelBasis σ c i : B) = c.repr t i := by
    change regularTrace ℚ B ((t : B) * (traceLevelBasis σ c i : B)) = _
    have h := c.sum_repr t
    conv_lhs => rw [← h]
    change regularTrace ℚ B (((rationalLevels σ).subtype (∑ j, c.repr t j • c j)) * _) = _
    rw [map_sum, Finset.sum_mul, map_sum]
    simp only [map_smul,Submodule.subtype_apply,smul_mul_assoc,← levelTraceCoordinates_apply,
      ← traceLevelBasis_repr]
    simp [Finsupp.single_apply]
  simp only [rationalModulationParameter,he,c.sum_repr]

/-- Diagonal rational right multiplication at the real and finite places. -/
def frameAdelicRight (u : B) (x : Z) : Z :=
  (frameRight (1 ⊗ₜ[ℚ] u) x.1,frameRight (1 ⊗ₜ[ℚ] u) x.2)

local notation "R" => frameAdelicRight

/-- A rational two by two matrix acting on the right, realized by a word
in the phase rotation and rational shears. -/
def IsFramePhaseWord (p q v w : B) : Prop :=
  ∃ γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear σ c)),
    ∀ x y : Z, γ (x,y) = (R p x + R v y,R q x + R w y)

theorem isFramePhaseWord_shear (t : B) (ht : σ t = t) : IsFramePhaseWord σ c 1 t 0 1 := by
  let u := regularTraceDual ℚ B t
  have h : (rationalModulationParameter σ c u : B) = t :=
    congrArg Subtype.val (rationalModulationParameter_traceDual σ c ⟨t,sub_eq_zero.mpr ht⟩)
  refine ⟨frameRationalShear σ c u,Subgroup.subset_closure (mem_insert_of_mem _ (mem_range_self u)),?_⟩
  intro x y
  change (x,y + frameModulationShift σ c (u.baseChange ℝ) (u.baseChange Af) x) = _
  rw [frameModulationShift, frameModulationParameter_rational, frameModulationParameter_rational, h]
  simp [frameAdelicRight,frameRight,← Algebra.TensorProduct.one_def,add_comm]

theorem isFramePhaseWord_rotation : IsFramePhaseWord σ c 0 1 (-1) 0 := by
  refine ⟨framePhaseRotation,Subgroup.subset_closure (mem_insert _ _),?_⟩
  intro x y
  change (-y,x) = _
  simp [frameAdelicRight,frameRight,TensorProduct.tmul_neg,← Algebra.TensorProduct.one_def]
  rfl

variable {σ c}

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem right_expand (a p v : B) (x y : Z) :
    R a (R p x + R v y) = R (p * a) x + R (v * a) y := by
  simp only [frameAdelicRight,frameRight_add,← frameRight_mul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,Prod.mk_add_mk]

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem right_sum (a b : B) (x : Z) : R (a + b) x = R a x + R b x := by
  simp [frameAdelicRight,TensorProduct.tmul_add,frameRight,mul_add]

theorem IsFramePhaseWord.mul {p q v w a b e f : B}
    (h : IsFramePhaseWord σ c p q v w) (h' : IsFramePhaseWord σ c a b e f) :
    IsFramePhaseWord σ c (p*a + q*e) (p*b + q*f) (v*a + w*e) (v*b + w*f) := by
  obtain ⟨γ,hγ,he⟩ := h
  obtain ⟨δ,hδ,hd⟩ := h'
  refine ⟨δ * γ,mul_mem hδ hγ,?_⟩
  intro x y
  rw [Equiv.Perm.mul_apply,he,hd]
  simp only [right_expand,right_sum]
  congr 1 <;> abel

variable (σ c)

theorem isFramePhaseWord_diagonal (t : Bˣ) (ht : σ (t : B) = t) :
    IsFramePhaseWord σ c (t : B) 0 0 (↑t⁻¹ : B) := by
  have hi : σ (↑t⁻¹ : B) = (↑t⁻¹ : B) := by
    change (σ.units t⁻¹ : B) = _
    rw [σ.units_inv,show σ.units t = t from Units.ext ht]
  have h := isFramePhaseWord_shear σ c (t : B) ht
  have h' := isFramePhaseWord_shear σ c (↑t⁻¹ : B) hi
  have j := isFramePhaseWord_rotation σ c
  have k := ((((h.mul j).mul h').mul j).mul h).mul j
  simpa using k

/-- The diagonal parameters obtained by multiplying symmetric units. -/
def frameLeviParameters : Subgroup Bˣ := Subgroup.closure {u | σ (u : B) = u}

private theorem isFramePhaseWord_one : IsFramePhaseWord σ c 1 0 0 1 := by
  simpa using isFramePhaseWord_diagonal σ c 1 (by simp)

variable {σ}

theorem isFramePhaseWord_levi {p : Bˣ} (hp : p ∈ frameLeviParameters σ) :
    IsFramePhaseWord σ c (p : B) 0 0 (σ (↑p⁻¹ : B)) := by
  change p ∈ Subgroup.closure {u : Bˣ | σ (u : B) = u} at hp
  suffices IsFramePhaseWord σ c (p : B) 0 0 (σ (↑p⁻¹ : B)) ∧
      IsFramePhaseWord σ c (↑p⁻¹ : B) 0 0 (σ (p : B)) from this.1
  induction hp using Subgroup.closure_induction with
  | mem t ht =>
    change σ (t : B) = t at ht
    have hi : σ (↑t⁻¹ : B) = (↑t⁻¹ : B) := by
      change (σ.units t⁻¹ : B) = _
      rw [σ.units_inv,show σ.units t = t from Units.ext ht]
    rw [ht,hi]
    exact ⟨isFramePhaseWord_diagonal σ c t ht,by simpa using isFramePhaseWord_diagonal σ c t⁻¹ hi⟩
  | one => simp [isFramePhaseWord_one σ c]
  | mul _ _ _ _ hx hy =>
    exact ⟨by simpa [σ.apply_mul] using hx.1.mul hy.1,by simpa [σ.apply_mul] using hy.2.mul hx.2⟩
  | inv _ _ hx => simpa using hx.symm

theorem isFramePhaseWord_lower (v : B) (hv : σ v = v) : IsFramePhaseWord σ c 1 0 v 1 := by
  have j := isFramePhaseWord_rotation σ c
  have n := isFramePhaseWord_shear σ c (-v) (by simp [hv])
  simpa using ((((j.mul n).mul j).mul j).mul j)

/-- Factor a rational matrix through the chart with invertible upper left entry. -/
theorem isFramePhaseWord_of_pivot {p : Bˣ} {q v w : B} (hp : p ∈ frameLeviParameters σ)
    (hq : σ ((↑p⁻¹ : B) * q) = (↑p⁻¹ : B) * q)
    (hv : σ (v * (↑p⁻¹ : B)) = v * (↑p⁻¹ : B))
    (hw : w = v * (↑p⁻¹ : B) * q + σ (↑p⁻¹ : B)) :
    IsFramePhaseWord σ c (p : B) q v w := by
  have h := (isFramePhaseWord_lower c _ hv).mul (isFramePhaseWord_levi c hp)
  have he : IsFramePhaseWord σ c (p : B) 0 v (σ (↑p⁻¹ : B)) := by
    simpa [mul_assoc] using h
  simpa [hw,mul_assoc] using he.mul (isFramePhaseWord_shear σ c _ hq)

end Langlands.Global.WeilSiegel
