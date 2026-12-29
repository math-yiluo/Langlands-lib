import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTwistSpan

/-! # Spectral shifts on all restricted weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight SmoothModel
open scoped Classical ComplexOrder

variable {n : ℕ} {κ : Kind} {L : Levi κ n}

/-- Complex coordinates of an integral weight or cocharacter. -/
def asComplex (x : Lattice n) : Fin n → ℂ := fun i => (x i : ℂ)

/-- The vector of exponents in the ambient classical coordinates. -/
def exponentVector (z : L.splitCenter →₀ ℂ) : Fin n → ℂ :=
  ∑ y ∈ z.support, z y • asComplex y.val

theorem weightShift_dot (z : L.splitCenter →₀ ℂ) (x : Lattice n) :
    weightShift z (restrict L x) = asComplex x ⬝ᵥ exponentVector z := by
  rw [weightShift_restrict, exponentVector, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [dotProduct_smul, smul_eq_mul]
  simp [dotProduct, asComplex]

private theorem orthogonal {v : Fin n → ℂ}
    (ho : ∀ x : L.splitCenter, asComplex x.val ⬝ᵥ v = 0) (z : L.splitCenter →₀ ℂ) :
    star (exponentVector z) ⬝ᵥ v = 0 := by
  rw [exponentVector, star_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hr : star (asComplex y.val) = asComplex y.val := by
    ext i
    simp [asComplex]
  rw [star_smul, smul_dotProduct, hr, ho y, smul_zero]

theorem exponentVector_ext {z z' : L.splitCenter →₀ ℂ}
    (he : ∀ x : L.splitCenter,
      weightShift z (restrict L x.val) = weightShift z' (restrict L x.val)) :
    exponentVector z = exponentVector z' := by
  have ho (x : L.splitCenter) :
      asComplex x.val ⬝ᵥ (exponentVector z - exponentVector z') = 0 := by
    rw [dotProduct_sub, ← weightShift_dot, ← weightShift_dot, he x, sub_self]
  apply sub_eq_zero.mp
  rw [← dotProduct_star_self_eq_zero, star_sub, sub_dotProduct,
    orthogonal ho z, orthogonal ho z', sub_self]

namespace SplitMatrices

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} {h : SplitMatrices L S} {e : ℝˣ}

theorem exponentVector_eq {z z' : L.splitCenter →₀ ℂ}
    (he : h.twist e z = h.twist e z') : exponentVector z = exponentVector z' := by
  apply exponentVector_ext
  intro x
  apply mul_left_cancel₀ (show (e.val : ℂ) ≠ 0 by exact_mod_cast e.ne_zero)
  rw [← h.twist_eval, ← h.twist_eval, he]

theorem weightShift_eq {z z' : L.splitCenter →₀ ℂ}
    (he : h.twist e z = h.twist e z') (x : Lattice n) :
    weightShift z (restrict L x) = weightShift z' (restrict L x) := by
  rw [weightShift_dot, weightShift_dot, exponentVector_eq he]

namespace Spans

variable (hs : h.Spans) (e : ℝˣ)

/-- A linear choice of central cocharacter expansion. -/
def lift : S.ComplexDual →ₗ[ℂ] (L.splitCenter →₀ ℂ) :=
  ((h.twistMap e).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hs.twist_surjective e))).choose

theorem twist_lift (ν : S.ComplexDual) : h.twist e (hs.lift e ν) = ν :=
  DFunLike.congr_fun ((h.twistMap e).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hs.twist_surjective e))).choose_spec ν

/-- Spectral argument, independent of the lift on restrictions of lattice weights. -/
def shift (ν : S.ComplexDual) : Weight n →+ ℂ := weightShift (hs.lift e ν)

theorem shift_twist (z : L.splitCenter →₀ ℂ) (x : Lattice n) :
    hs.shift e (h.twist e z) (restrict L x) = weightShift z (restrict L x) :=
  weightShift_eq (hs.twist_lift e _) x

theorem shift_eval (ν : S.ComplexDual) (x : L.splitCenter) :
    (e.val : ℂ) * hs.shift e ν (restrict L x.val) = ν (h.eval x.val) := by
  rw [shift, ← h.twist_eval, hs.twist_lift]

/-- Complex linear functional giving the shift of a weight. -/
def shiftMap (β : Weight n) : S.ComplexDual →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun y : L.splitCenter => (β y.val : ℂ))).comp (hs.lift e)

theorem shiftMap_apply (β : Weight n) (ν : S.ComplexDual) :
    hs.shiftMap e β ν = hs.shift e ν β := rfl

end Spans
end SplitMatrices
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
