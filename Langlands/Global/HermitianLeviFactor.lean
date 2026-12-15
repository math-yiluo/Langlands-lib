import Langlands.Global.HermitianStandardReduction

/-! # Separating the Levi factor of a rational plane isometry -/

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

/-- The diagonal phase action with parameters `d` and `σ(d⁻¹)`. -/
def framePhaseLevi (d : Bˣ) : FramePhasePerm (B := B) :=
  (adelicFrameRight d).toEquiv.prodCongr (adelicFrameRight (σ.units d⁻¹)).toEquiv

/-- After factoring off one rational diagonal on the right, the matrix
acts by a word in the phase rotation and rational shears. -/
def HasFrameLeviFactor (x y : B × B) : Prop :=
  ∃ d : Bˣ, IsFramePhaseWord σ c (x.1 * (↑d⁻¹ : B)) (y.1 * σ d)
    (x.2 * (↑d⁻¹ : B)) (y.2 * σ d)

omit [IsSimpleRing B] [Module.Finite ℚ B] in
theorem StandardColumns.levi {x y : B × B} (h : StandardColumns σ x y) (d : Bˣ) :
    StandardColumns σ (columnRight x (↑d⁻¹ : B)) (columnRight y (σ d)) := by
  simp only [StandardColumns, skewColumnPair_columnRight_left, skewColumnPair_columnRight_right,
    h.1, h.2.1,h.2.2,zero_mul,mul_zero,mul_one,← σ.apply_mul,d.mul_inv,σ.apply_one,and_self]

private theorem word_one_pivot {v q w : B} (h : StandardColumns σ (1,v) (q,w)) :
    IsFramePhaseWord σ c 1 q v w := by
  rcases h with ⟨hv,hw,hq⟩
  simp only [skewColumnPair,σ.apply_one,one_mul,mul_one,sub_eq_zero] at hv hw hq
  have hv' := hv.symm
  rw [hv'] at hw
  have hw' : w = v*q + 1 := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hw
  rw [hw',σ.apply_add,σ.apply_mul,σ.apply_one,hv',mul_add,add_mul,mul_one,one_mul,
    mul_assoc] at hq
  have hq' := add_left_cancel hq
  rw [hw']
  simpa using (isFramePhaseWord_lower c v hv').mul (isFramePhaseWord_shear σ c q hq')

private theorem factor_unit_pivot {p q v w : B} (h : StandardColumns σ (p,v) (q,w))
    (hp : IsUnit p) : HasFrameLeviFactor σ c (p,v) (q,w) := by
  obtain ⟨d,rfl⟩ := hp
  have he := h.levi σ d
  simp only [columnRight, d.mul_inv] at he
  refine ⟨d,?_⟩
  simpa only [d.mul_inv] using word_one_pivot σ c he

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem rotate_standard (p q v w : B) (h : StandardColumns σ (p,v) (q,w)) :
    StandardColumns σ (v,-p) (w,-q) := by
  simpa [StandardColumns,skewColumnPair,sub_eq_add_neg,add_comm] using h

/-- A nonzero entry in the first column can be used as pivot over a division algebra. -/
theorem StandardColumns.hasFrameLeviFactor (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
    {x y : B × B} (h : StandardColumns σ x y) : HasFrameLeviFactor σ c x y := by
  obtain ⟨p,v⟩ := x
  obtain ⟨q,w⟩ := y
  by_cases hp : p = 0
  · have hv : v ≠ 0 := by
      intro hv
      have he := h.2.1
      simp [skewColumnPair,hp,hv] at he
    obtain ⟨d,hd⟩ := factor_unit_pivot σ c (rotate_standard σ p q v w h) (hdiv v hv)
    have j := isFramePhaseWord_rotation σ c
    refine ⟨d,?_⟩
    simpa using (((j.mul j).mul j).mul hd)
  exact factor_unit_pivot σ c h (hdiv p hp)

local notation "R" => frameAdelicRight

/-- The two permutations act successively in the order of right multiplication. -/
theorem HasFrameLeviFactor.realize {p q v w : B} (h : HasFrameLeviFactor σ c (p,v) (q,w)) :
    ∃ (d : Bˣ) (γ : FramePhasePerm (B := B)),
      γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear σ c)) ∧
      ∀ x y : Z, (framePhaseLevi σ d * γ) (x,y) = (R p x + R v y,R q x + R w y) := by
  obtain ⟨d,γ,hγ,he⟩ := h
  refine ⟨d,γ,hγ,?_⟩
  intro x y
  rw [Equiv.Perm.mul_apply,he]
  change (R (d : B) (R (p * (↑d⁻¹ : B)) x + R (v * (↑d⁻¹ : B)) y),
    R (σ (↑d⁻¹ : B)) (R (q * σ d) x + R (w * σ d) y)) = _
  have hd : σ (d : B) * σ (↑d⁻¹ : B) = 1 := by rw [← σ.apply_mul,d.inv_mul,σ.apply_one]
  simp only [frameAdelicRight,frameRight_add,← frameRight_mul,
    Algebra.TensorProduct.tmul_mul_tmul,Prod.mk_add_mk,mul_assoc,d.inv_mul,hd,mul_one]

end Langlands.Global.WeilSiegel
