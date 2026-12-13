import Langlands.Representation.RealReductive.CoefficientNormComparison
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement

/-! # Continuous functionals producing compact-bifinite coefficients -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open scoped InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.CompactCompression

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)
    (π : HilbertRepresentation.{v,w} G) (F : π.Space →L[ℂ] ℂ)

local notation "Kc" => R.maximalCompact

/-- Coefficients restricted to the compact subgroup, as continuous functions. -/
def compactCoefficientMap : π.Space →ₗ[ℂ] C(Kc, ℂ) where
  toFun x := ⟨fun k => F (π.action (k : G) x), F.continuous.comp
    (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))⟩
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure R.maximalCompact)
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

local notation "M" => compactCoefficientMap R π F

/-- Pair the coefficient of a vector with that of a variable vector over the
compact group. The resulting functional is continuous in the original norm. -/
def pairedFunctional (x : π.Space) : π.Space →L[ℂ] ℂ :=
  F.comp (average Kc ν π (star (M x)))

local notation "B" => pairedFunctional R π F ν

omit [ν.IsHaarMeasure] in
theorem pairedFunctional_apply (x y : π.Space) : B x y = ⟪ContinuousMap.toLp 2 ν ℂ (M x), ContinuousMap.toLp 2 ν ℂ (M y)⟫_ℂ := by
  have hi : Integrable (fun k : Kc => star (M x) k • π.action (k : G) y) ν :=
    integrable_compactWeightedOrbit ν π.action π.continuous_action
      ⟨Subtype.val, continuous_subtype_val⟩ _ _
  change F (average Kc ν π (star (M x)) y) =
    ⟪ContinuousMap.toLp 2 ν ℂ (M x), ContinuousMap.toLp 2 ν ℂ (M y)⟫_ℂ
  rw [average_apply, ← F.integral_comp_comm hi, ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with k
  rw [map_smul, smul_eq_mul, mul_comm, ContinuousMap.star_apply]
  rfl

theorem pairedFunctional_ne (x : π.Space) (hx : F x ≠ 0) : B x x ≠ 0 := by
  rw [pairedFunctional_apply, ne_eq, inner_self_eq_zero]
  intro h
  have he : M x = 0 := ContinuousMap.toLp_injective ν (show
      ContinuousMap.toLp 2 ν ℂ (M x) = ContinuousMap.toLp 2 ν ℂ (0 : C(Kc, ℂ)) by
    rw [map_zero]; exact h)
  have := DFunLike.congr_fun he 1
  change F (π.action (1 : G) x) = 0 at this
  rw [map_one, one_apply_eq_self] at this
  exact hx this

variable [ν.IsMulRightInvariant]

omit [ν.IsHaarMeasure] in
theorem pairedFunctional_move (x y : π.Space) (k : Kc) :
    B x (π.action (k : G) y) = B (π.action ((k⁻¹ : Kc) : G) x) y := by
  rw [pairedFunctional_apply, pairedFunctional_apply]
  simp only [ContinuousMap.inner_toLp]
  conv_rhs => rw [← integral_mul_right_eq_self _ k]
  apply integral_congr_ae
  filter_upwards with l
  have he (z : π.Space) (a b : Kc) : M (π.action (b : G) z) a = M z (a*b) := by
    change F (π.action (a : G) (π.action (b : G) z)) = F (π.action ((a : G) * (b : G)) z)
    rw [map_mul]; rfl
  rw [he, he, mul_inv_cancel_right]

omit [ν.IsHaarMeasure] in
theorem pairedFunctional_bifinite (x y : π.Space)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) Kc)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) Kc) :
    IsKBifiniteFunction R (fun g => B x (π.action g y)) := by
  let ρ := (linearRepresentation π.action).comp (Kc).subtype
  let U := orbitSpan ρ x
  let V := orbitSpan ρ y
  let : FiniteDimensional ℂ U := hx
  let : FiniteDimensional ℂ V := hy
  let e := Module.finBasis ℂ U
  let L (i : Fin (Module.finrank ℂ U)) : V →ₗ[ℂ] G → ℂ :=
    LinearMap.pi fun g => (B (e i : π.Space)).toLinearMap.comp
      ((π.action g).toLinearMap.comp V.subtype)
  let W : Submodule ℂ (G → ℂ) := ⨆ i, (L i).range
  have : FiniteDimensional ℂ W := by unfold W; infer_instance
  unfold IsKBifiniteFunction
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k,l⟩,rfl⟩
  let a : U := ⟨_, action_mem_orbitSpan ρ k⁻¹ x⟩
  let b : V := ⟨_, action_mem_orbitSpan ρ l y⟩
  have ha : (a : π.Space) = ∑ i, e.repr a i • (e i : π.Space) := by
    change U.subtype a = ∑ i, e.repr a i • U.subtype (e i)
    simpa only [map_sum, map_smul] using congrArg U.subtype (e.sum_repr a).symm
  have he : (fun g : G => B x (π.action ((k : G) * g * (l : G)) y)) =
      ∑ i, star (e.repr a i) • L i b := by
    funext g
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, pairedFunctional_move]
    change B (a : π.Space) (π.action g (b : π.Space)) = _
    rw [ha, pairedFunctional_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, sum_inner, inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pairedFunctional_apply]
    rfl
  change (fun g : G => B x (π.action ((k : G) * g * (l : G)) y)) ∈ W
  rw [he]
  exact W.sum_mem fun i _ => W.smul_mem _ ((le_iSup (fun j => (L j).range) i) ⟨b,rfl⟩)

include ν in
/-- A nonzero compact-finite vector can be detected by a continuous functional
whose coefficients against all compact-finite vectors are compact-bifinite. -/
theorem exists_bifinite_functional (x : π.Space) (hx : x ≠ 0)
    (hxK : x ∈ kFiniteVectors (linearRepresentation π.action) Kc) :
    ∃ ℓ : π.Space →L[ℂ] ℂ, ℓ x ≠ 0 ∧ ∀ y ∈ kFiniteVectors (linearRepresentation π.action) Kc,
      IsKBifiniteFunction R (fun g => ℓ (π.action g y)) := by
  refine ⟨pairedFunctional R π (innerSL ℂ x) ν x, pairedFunctional_ne R π _ ν x ?_,
    fun y hy => pairedFunctional_bifinite R π _ ν x y hxK hy⟩
  exact inner_self_ne_zero.mpr hx

end Langlands.RealReductive.CompactCompression
