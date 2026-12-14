import Langlands.Representation.RealReductive.CartanSliceDiscriminant
import Langlands.Representation.RealReductive.RealCartanRankOneRayDenominator

/-! # The simple wall zero of the split Cartan denominator -/

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private sliceWeight_positiveSystem sliceWeight_injective from
  Langlands.Representation.RealReductive.CartanSliceDiscriminant

private theorem simple_prod_zero {ι : Type*} [Fintype ι] (a v : ι → ℂ) (u : ℂ) (i : ι)
    (ha : a i = 1) (hv : v i ≠ 0) (huniq : ∀ j, a j = 1 → j = i) :
    deriv (fun t : ℝ => Complex.exp (t • u) *
      ∏ j, (1 - a j * Complex.exp (t • v j))) 0 ≠ 0 := by
  let f (j : ι) (t : ℝ) := 1 - a j * Complex.exp (t • v j)
  let g (t : ℝ) := Complex.exp (t • u) * ∏ j ∈ Finset.univ.erase i, f j t
  have he (t : ℝ) : Complex.exp (t • u) * ∏ j, (1 - a j * Complex.exp (t • v j)) =
      g t * f i t := by
    unfold g
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hg : g 0 ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    apply sub_ne_zero.mpr
    simpa [eq_comm] using (mt (huniq j) (Finset.mem_erase.mp hj).1)
  have hd : DifferentiableAt ℝ g 0 := by
    unfold g f
    fun_prop
  have hf : HasDerivAt (f i) (-(v i)) 0 := by
    simpa [f, ha] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v i)).cexp.const_mul (a i)).const_sub 1
  simp_rw [he]
  change deriv (g * f i) 0 ≠ 0
  rw [(hd.hasDerivAt.mul hf).deriv, show f i 0 = 0 by simp [f,ha], mul_zero, zero_add]
  exact mul_ne_zero hg (neg_ne_zero.mpr hv)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α : h →ₗ[ℝ] ℂ}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

namespace RealCartanRootTriple

local notation "H" => R.cartanSliceSubalgebra h
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv h)
local notation "Z" => rankOneRootKernel α

variable {X : R.cartanSliceSubalgebra h} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α) {b : R.cartanSubgroup h}
  (hb : IsRankOneCartanWall α b)

include hh hα hb in
/-- Exactly one negative letter has eigenvalue one at a rank-one wall. -/
theorem exists_unique_wall_letter :
    ∃ i : B.NegativeLetterIndex,
      (R.cartanSliceWeight B i = α ∨ R.cartanSliceWeight B i = -α) ∧
      R.cartanSliceAdjointEigenvalue B (b : G) i = 1 ∧
      ∀ j : B.NegativeLetterIndex, R.cartanSliceAdjointEigenvalue B (b : G) j = 1 → j = i := by
  have hs := sliceWeight_positiveSystem R B hh
  have hex : ∃ i : B.NegativeLetterIndex,
      R.cartanSliceWeight B i = α ∨ R.cartanSliceWeight B i = -α := by
    rcases (hs.1 α).mp hα.1 with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Or.inr hi⟩
  obtain ⟨i, hi⟩ := hex
  have he (j : B.NegativeLetterIndex) : R.cartanSliceAdjointEigenvalue B (b : G) j = 1 ↔
      R.cartanSliceWeight B j = α ∨ R.cartanSliceWeight B j = -α := by
    rw [R.cartanSliceAdjointEigenvalue_eq_rootCharacter B hh b j]
    exact hb _ (R.isCartanRoot_sliceWeight B j)
  refine ⟨i, hi, (he i).mpr hi, fun j hj => sliceWeight_injective R B ?_⟩
  have hne : R.cartanSliceWeight B j ≠ - R.cartanSliceWeight B i := by
    intro hji
    exact hs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hji⟩)
  change R.cartanSliceWeight B j = R.cartanSliceWeight B i
  rcases hi with hi | hi <;> rcases (he j).mp hj with hj | hj <;> simp [hi,hj] at hne ⊢

/-- The chamber denominator pulled back to the split ray through the wall. -/
def splitWallDenominator (b : R.cartanSubgroup h) (ρ : H →ₗ[ℂ] ℂ) (p : Z × ℝ) : ℂ :=
  cartanChamberDenominator B ρ e (R.cartanSliceAdjointEigenvalue B (b : G))
    (p.1.val + p.2 • P.coroot)

include hh hα hb in
set_option maxHeartbeats 800000 in
theorem splitWallDenominator_simple_zero (ρ : H →ₗ[ℂ] ℂ) :
    (∀ z, P.splitWallDenominator B b ρ (z,0) = 0) ∧
      rankOneWallDerivative (P.splitWallDenominator B b ρ) 0 ≠ 0 := by
  obtain ⟨i,hi,ha,huniq⟩ := exists_unique_wall_letter B hh hα hb
  let a (j : B.NegativeLetterIndex) := R.cartanSliceAdjointEigenvalue B (b : G) j
  let v (j : B.NegativeLetterIndex) := R.cartanSliceWeight B j
  let u := R.cartanSliceRestrictForm h ρ
  have he (z : Z) (t : ℝ) : P.splitWallDenominator B b ρ (z,t) =
      Complex.exp (u (z.val + t • P.coroot)) *
        ∏ j, (1 - a j * Complex.exp (v j (z.val + t • P.coroot))) := rfl
  constructor
  · intro z
    have hz : α z.val = 0 := Complex.ext z.property (hα.2 z.val)
    have hz' : v i z.val = 0 := by rcases hi with hi|hi <;> simp [v,hi,hz]
    rw [he, zero_smul, add_zero, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [hz', show a i = 1 from ha]
  · have hn : α P.coroot ≠ 0 := fun hzero => by
      have := P.coroot_value
      rw [hzero, Complex.zero_re] at this
      norm_num at this
    have hv : v i P.coroot ≠ 0 := by rcases hi with hi|hi <;> simp [v,hi,hn]
    unfold rankOneWallDerivative
    simp only [he, Submodule.coe_zero, zero_add, map_smul]
    exact simple_prod_zero a (fun j => v j P.coroot) (u P.coroot) i ha hv huniq

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
