import Langlands.Covering.KazhdanPatterson.KPWhittakerTorusCoordinates
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction
import Langlands.Covering.KazhdanPatterson.KPSimpleTestVector

/-! # Coordinates of functionals on the inducing space of a principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

include hn in
/-- The inducing subgroup has finite index. -/
theorem subgroup_finiteIndex : P.subgroup.FiniteIndex := by
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have : (Subgroup.center T̃).FiniteIndex := hN.isSpecialPair.finiteIndex
  exact Subgroup.finiteIndex_of_le hLag.center_le

include hn in
/-- The inducing space of a principal series is finite-dimensional. -/
theorem finiteDimensional_torusRepresentation :
    letI := D.topology
    FiniteDimensional ℂ P.torusRepresentation.obj.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  exact finiteDimensional_smoothInduced_lagrangian (isHeisenbergType_leviPreimage_singletons σ hn)
    (isLagrangian_of_isMaximalCommutative σ P.maximal) P.character

/-- Two vectors of the inducing space with the same torus evaluations are equal. -/
theorem ext_torusEvaluation {v w : letI := D.topology; P.torusRepresentation.obj.obj}
    (h : ∀ y : T̃, P.torusEvaluation y v = P.torusEvaluation y w) : v = w := by
  let : TopologicalSpace σ.Extension := D.topology
  exact Subtype.ext (Subtype.ext (funext h))

/-- Torus evaluations commute with scalar multiplication. -/
theorem torusEvaluation_smul_eq (y : T̃) (c : ℂ)
    (w : letI := D.topology; P.torusRepresentation.obj.obj) :
    letI := D.topology
    P.torusEvaluation y (c • w) = c * P.torusEvaluation y w := rfl

/-- Torus evaluations commute with finite sums. -/
theorem torusEvaluation_sum {ι : Type*} (y : T̃) (s : Finset ι)
    (f : ι → letI := D.topology; P.torusRepresentation.obj.obj) :
    letI := D.topology
    P.torusEvaluation y (∑ i ∈ s, f i) = ∑ i ∈ s, P.torusEvaluation y (f i) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact map_sum (P.torusEvaluation y) f s

include hn in
/-- The vector supported on the inducing subgroup and equal to its character there
(`lagrangianDelta`). -/
def torusDeltaOne : letI := D.topology; P.torusRepresentation.obj.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space T̃ := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons (r + 1)) σ))
  let : NonarchimedeanGroup T̃ :=
    subgroupNonarchimedean (leviPreimage (BlockShape.singletons (r + 1)) σ)
  exact ⟨lagrangianDelta P.character,
    lagrangianDelta_mem_smoothVectors (isHeisenbergType_leviPreimage_singletons σ hn)
      (isLagrangian_of_isMaximalCommutative σ P.maximal) P.character P.continuous_character⟩

/-- The delta vector at `x`: the right translate of `torusDeltaOne` by `x⁻¹`, supported on the
coset `Ω x` of the inducing subgroup `Ω`. -/
def torusDelta (x : T̃) : letI := D.topology; P.torusRepresentation.obj.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  exact P.torusRepresentation.obj.representation x⁻¹ (P.torusDeltaOne hn)

open Classical in
/-- `v_y(δ_x) = ω'(y x⁻¹)` if `y x⁻¹` lies in the inducing subgroup, and `0` otherwise. -/
theorem torusEvaluation_torusDelta (x y : T̃) :
    letI := D.topology
    P.torusEvaluation y (P.torusDelta hn x) =
      if h : y * x⁻¹ ∈ P.subgroup then ((P.character ⟨_, h⟩ : ℂˣ) : ℂ) else 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  change (lagrangianDelta P.character).1 (y * x⁻¹) = _
  by_cases h : y * x⁻¹ ∈ P.subgroup
  · rw [lagrangianDelta_apply_of_mem P.character h, dite_eq_left h]
  · rw [lagrangianDelta_apply_of_not_mem P.character h, dite_eq_right h]

theorem torusEvaluation_torusDelta_of_mem {x y : T̃} (h : y * x⁻¹ ∈ P.subgroup) :
    letI := D.topology
    P.torusEvaluation y (P.torusDelta hn x) = ((P.character ⟨_, h⟩ : ℂˣ) : ℂ) := by
  classical
  rw [torusEvaluation_torusDelta, dite_eq_left h]

theorem torusEvaluation_torusDelta_of_not_mem {x y : T̃} (h : y * x⁻¹ ∉ P.subgroup) :
    letI := D.topology
    P.torusEvaluation y (P.torusDelta hn x) = 0 := by
  classical
  rw [torusEvaluation_torusDelta, dite_eq_right h]

theorem torusEvaluation_torusDelta_self (x : T̃) :
    letI := D.topology
    P.torusEvaluation x (P.torusDelta hn x) = 1 := by
  have h : x * x⁻¹ ∈ P.subgroup := by rw [mul_inv_cancel]; exact P.subgroup.one_mem
  rw [torusEvaluation_torusDelta_of_mem hn P h]
  have h1 : (⟨x * x⁻¹, h⟩ : P.subgroup) = 1 := Subtype.ext (mul_inv_cancel x)
  rw [h1, map_one, Units.val_one]

/-- Translating the point of a delta vector by an element `h` of the inducing subgroup multiplies
it by `ω'(h)⁻¹`. -/
theorem torusDelta_mul_left {h : T̃} (hh : h ∈ P.subgroup) (x : T̃) :
    letI := D.topology
    P.torusDelta hn (h * x) = ((P.character ⟨h, hh⟩ : ℂˣ) : ℂ)⁻¹ • P.torusDelta hn x := by
  let : TopologicalSpace σ.Extension := D.topology
  apply P.ext_torusEvaluation
  intro y
  rw [P.torusEvaluation_smul_eq]
  have e : y * (h * x)⁻¹ = y * x⁻¹ * h⁻¹ := by group
  by_cases hy : y * x⁻¹ ∈ P.subgroup
  · have hy' : y * (h * x)⁻¹ ∈ P.subgroup := by
      rw [e]; exact P.subgroup.mul_mem hy (P.subgroup.inv_mem hh)
    rw [torusEvaluation_torusDelta_of_mem hn P hy', torusEvaluation_torusDelta_of_mem hn P hy]
    have h2 : (⟨y * (h * x)⁻¹, hy'⟩ : P.subgroup) = ⟨y * x⁻¹, hy⟩ * (⟨h, hh⟩ : P.subgroup)⁻¹ :=
      Subtype.ext e
    rw [h2, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    ring
  · have hy' : y * (h * x)⁻¹ ∉ P.subgroup := fun h' => hy (by
      have := P.subgroup.mul_mem h' hh
      rwa [e, inv_mul_cancel_right] at this)
    rw [torusEvaluation_torusDelta_of_not_mem hn P hy', torusEvaluation_torusDelta_of_not_mem hn P hy,
      mul_zero]

set_option maxHeartbeats 2000000 in
/-- Every vector of the inducing space is the combination `∑ v(x_q) δ_{x_q}` over chosen
representatives `x_q` of the cosets of the inducing subgroup. -/
theorem eq_sum_torusDelta [Fintype (T̃ ⧸ P.subgroup)]
    (v : letI := D.topology; P.torusRepresentation.obj.obj) :
    letI := D.topology
    v = ∑ q : T̃ ⧸ P.subgroup, P.torusEvaluation q.out v • P.torusDelta hn q.out := by
  let : TopologicalSpace σ.Extension := D.topology
  have hnorm := P.subgroup_normal
  apply P.ext_torusEvaluation
  intro y
  refine Eq.trans ?_ (P.torusEvaluation_sum y Finset.univ
    (fun q : T̃ ⧸ P.subgroup => P.torusEvaluation q.out v • P.torusDelta hn q.out)).symm
  rw [Finset.sum_eq_single (QuotientGroup.mk y)]
  · have hq : y * (QuotientGroup.mk y : T̃ ⧸ P.subgroup).out⁻¹ ∈ P.subgroup := by
      have h1 : (QuotientGroup.mk y : T̃ ⧸ P.subgroup).out⁻¹ * y ∈ P.subgroup :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      exact hnorm.mem_comm h1
    rw [P.torusEvaluation_smul_eq, torusEvaluation_torusDelta_of_mem hn P hq]
    have hv : P.torusEvaluation ((⟨_, hq⟩ : P.subgroup) * (QuotientGroup.mk y : T̃ ⧸ P.subgroup).out) v
        = ((P.character ⟨_, hq⟩ : ℂˣ) : ℂ) *
          P.torusEvaluation (QuotientGroup.mk y : T̃ ⧸ P.subgroup).out v :=
      v.val.property ⟨_, hq⟩ _
    simp only [inv_mul_cancel_right] at hv
    rw [hv, mul_comm]
  · intro q _ hqy
    have hq : y * q.out⁻¹ ∉ P.subgroup := fun h => hqy (by
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.mpr (hnorm.mem_comm h))
    rw [P.torusEvaluation_smul_eq, torusEvaluation_torusDelta_of_not_mem hn P hq, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A functional on the inducing space that vanishes on every delta vector is zero. -/
theorem eq_zero_of_forall_torusDelta
    (ℓ : letI := D.topology; Module.Dual ℂ P.torusRepresentation.obj.obj)
    (h : ∀ x : T̃, ℓ (P.torusDelta hn x) = 0) : ℓ = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  have : P.subgroup.FiniteIndex := P.subgroup_finiteIndex hn
  let : Fintype (T̃ ⧸ P.subgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  apply LinearMap.ext
  intro v
  rw [P.eq_sum_torusDelta hn v, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun q _ => by rw [map_smul, h, smul_zero]

/-- On the delta vector at `x`, a torus evaluation at `y` is nonzero exactly when `y` and `x` lie
in the same coset of the inducing subgroup. -/
theorem torusEvaluation_torusDelta_ne_zero_iff (x y : T̃) :
    letI := D.topology
    P.torusEvaluation y (P.torusDelta hn x) ≠ 0 ↔ y * x⁻¹ ∈ P.subgroup := by
  constructor
  · intro h
    by_contra hy
    exact h (torusEvaluation_torusDelta_of_not_mem hn P hy)
  · intro hy
    rw [torusEvaluation_torusDelta_of_mem hn P hy]
    exact Units.ne_zero _

/-- The torus evaluation at `x`, as an element of the dual of the inducing space. -/
abbrev torusEvaluationDual (x : T̃) :
    letI := D.topology
    Module.Dual ℂ P.torusRepresentation.obj.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  exact P.torusEvaluation x

theorem torusEvaluationDual_apply (x : T̃)
    (v : letI := D.topology; P.torusRepresentation.obj.obj) :
    letI := D.topology
    P.torusEvaluationDual x v = P.torusEvaluation x v := rfl

set_option maxHeartbeats 2000000 in
/-- Every functional on the inducing space is the combination `∑ ℓ(δ_{x_q}) ev_{x_q}` of the torus
evaluations at chosen representatives `x_q` of the cosets of the inducing subgroup. -/
theorem eq_sum_torusEvaluationDual [Fintype (T̃ ⧸ P.subgroup)]
    (ℓ : letI := D.topology; Module.Dual ℂ P.torusRepresentation.obj.obj) :
    letI := D.topology
    ℓ = ∑ q : T̃ ⧸ P.subgroup, ℓ (P.torusDelta hn q.out) • P.torusEvaluationDual q.out := by
  let : TopologicalSpace σ.Extension := D.topology
  apply LinearMap.ext
  intro v
  have hv := P.eq_sum_torusDelta hn v
  have h1 : ℓ v = ∑ q : T̃ ⧸ P.subgroup, P.torusEvaluation q.out v * ℓ (P.torusDelta hn q.out) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul]
  rw [h1, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun q _ => by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, torusEvaluationDual_apply]

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
