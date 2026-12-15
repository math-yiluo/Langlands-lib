import Langlands.Global.UniformLatticePairs
import Langlands.Global.HermitianPhaseEntries

/-! # Short independent columns for the real skew-Hermitian plane -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A

/-- The diagonal embedding of rational columns at the real place. -/
def columnAtReal (x : B × B) : A × A := (1 ⊗ₜ[ℚ] x.1, 1 ⊗ₜ[ℚ] x.2)

/-- A shear followed by a reciprocal dilation. -/
def columnDeformation (t : ℝ) (z : A) : A × A →ₗ[ℝ] A × A where
  toFun x := (t⁻¹ • (x.1 + z * x.2), t • x.2)
  map_add' x y := by simp [mul_add, smul_add, add_add_add_comm]
  map_smul' c x := by simp [← smul_add, smul_comm c]

theorem columnDeformation_det {t : ℝ} (ht : 0 < t) (z : A) :
    (columnDeformation t z).det = 1 := by
  let b := Module.finBasis ℝ A
  have he : LinearMap.toMatrix (b.prod b) (b.prod b) (columnDeformation t z) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (t⁻¹ • LinearMap.id))
        (LinearMap.toMatrix b b (t⁻¹ • LinearMap.mul ℝ A z)) 0
        (LinearMap.toMatrix b b (t • LinearMap.id)) := by
    ext i j
    cases i <;> cases j <;> simp [LinearMap.toMatrix_apply, columnDeformation, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod b), he, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, mul_one, mul_one, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]

variable {ι : Type} [Fintype ι]

/-- Integral coordinates in a fixed rational basis, in both entries. -/
def columnLattice (b : Basis ι ℚ B) : Submodule ℤ (B × B) :=
  (Submodule.span ℤ (range b)).prod (Submodule.span ℤ (range b))

omit [Module.Finite ℚ B] [Fintype ι] in
private theorem column_descent (b : Basis ι ℚ B) (x : A × A)
    (hx : x ∈ Submodule.span ℤ (range ((b.baseChange ℝ).prod (b.baseChange ℝ)))) :
    ∃ p ∈ columnLattice b, columnAtReal p = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,rfl⟩
    have hb (j : ι) : b j ∈ Submodule.span ℤ (range b) := Submodule.subset_span (mem_range_self j)
    cases i with
    | inl j => exact ⟨(b j,0), ⟨hb j,Submodule.zero_mem _⟩, by ext <;> simp [columnAtReal]⟩
    | inr j => exact ⟨(0,b j), ⟨Submodule.zero_mem _,hb j⟩, by ext <;> simp [columnAtReal]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp [columnAtReal]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    exact ⟨p+q, Submodule.add_mem _ hp hq, by simp [columnAtReal, TensorProduct.tmul_add]⟩
  | smul a x _ hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    have he (v : B) : (1 ⊗ₜ[ℚ] (a • v) : A) = a • (1 ⊗ₜ[ℚ] v : A) :=
      map_zsmul (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A) a v
    exact ⟨a • p, Submodule.smul_mem _ a hp, Prod.ext (he p.1) (he p.2)⟩

private def columnLineMap (x : A × A) : A →ₗ[ℝ] A × A :=
  (LinearMap.mul ℝ A x.1).prod (LinearMap.mul ℝ A x.2)

omit [Module.Finite ℚ B] in
private theorem columnLine_injective (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
    (x : B × B) (hx : columnAtReal x ≠ 0) :
    Function.Injective (columnLineMap (columnAtReal x)) := by
  have hu (a : B) (ha : a ≠ 0) : IsUnit (1 ⊗ₜ[ℚ] a : A) :=
    (hdiv a ha).map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
  intro u v h
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hx (by simp [columnAtReal,h₁,h₂])
    exact (hu x.2 h₂).mul_right_inj.mp (congrArg Prod.snd h)
  · exact (hu x.1 h₁).mul_right_inj.mp (congrArg Prod.fst h)

/-- Independent columns over the rational algebra, with the second column
outside the right line through the nonzero first column. -/
def IndependentColumns (x y : B × B) : Prop :=
  x ≠ 0 ∧ ∀ d : B, (x.1 * d, x.2 * d) ≠ y

/-- Uniform short-column estimates for the family of real deformations. -/
theorem exists_short_columns [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
    (b : Basis ι ℚ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ z : A,
      ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ x ∈ columnLattice b ∧ y ∈ columnLattice b ∧
        IndependentColumns x y ∧ s * ‖columnDeformation t z (columnAtReal x)‖ ≤ C ∧
          ‖columnDeformation t z (columnAtReal y)‖ ≤ s * C := by
  obtain ⟨C,hC,h⟩ := hasReciprocalLatticePairs_span ((b.baseChange ℝ).prod (b.baseChange ℝ))
  refine ⟨C,hC,?_⟩
  intro t ht z
  have hu : IsUnit (columnDeformation t z).det := by rw [columnDeformation_det ht]; exact isUnit_one
  let g := LinearMap.equivOfIsUnitDet hu
  have hg : |g.toLinearMap.det| = 1 := by
    rw [show g.toLinearMap = _ from LinearMap.coe_equivOfIsUnitDet hu, columnDeformation_det ht, abs_one]
  obtain ⟨s,u,v,hs,hu',hv',h₀,hv,hsu,hsv⟩ := h g hg (fun x => (columnLineMap x).range) (by
    intro x hx hne
    obtain ⟨p,_,rfl⟩ := column_descent b x hx
    rw [LinearMap.finrank_range_of_inj (columnLine_injective hdiv p hne), Module.finrank_prod, two_mul])
  obtain ⟨x,hx,rfl⟩ := column_descent b u hu'
  obtain ⟨y,hy,rfl⟩ := column_descent b v hv'
  simp only [g, LinearMap.equivOfIsUnitDet_apply] at hsu hsv
  refine ⟨s,x,y,hs,hx,hy,⟨fun he => h₀ (by simp [he,columnAtReal]),?_⟩,hsu,hsv⟩
  rintro d rfl
  apply hv
  refine ⟨1 ⊗ₜ[ℚ] d, ?_⟩
  simp [columnLineMap, columnAtReal, Algebra.TensorProduct.tmul_mul_tmul]

end Langlands.Global.WeilSiegel
