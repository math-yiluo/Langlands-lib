import Langlands.Analysis.LpRightTranslate
import Langlands.Representation.RealReductive.CompactAverageWordCompression

/-! # Uniform Lᵖ comparisons among coefficients with one fixed functional -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.CompactRepresentativeWeights
  Langlands.FiniteVectors Langlands.LinearLieGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.CompactCompression

universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : HilbertRepresentation.{v,w} G)

omit [IsTopologicalGroup G] in
/-- A finite rank continuous image of a cyclic span already contains every
vector in the image of the whole representation. -/
theorem exists_orbitSpan_image (hirr : IsTopologicallyIrreducibleLC π.action)
    (P : π.Space →L[ℂ] π.Space) [FiniteDimensional ℂ P.range]
    (x : π.Space) (hx : x ≠ 0) (y : π.Space) :
    ∃ z ∈ orbitSpan (linearRepresentation π.action) x, P z = P y := by
  let ρ := linearRepresentation π.action
  let S := orbitSpan ρ x
  have hS (g : G) : S ∈ Module.End.invtSubmodule (π.action g).toLinearMap := by
    exact fun w hw => (orbitSubrepresentation ρ x).apply_mem_toSubmodule g hw
  have he : S.topologicalClosure = ⊤ := by
    refine (hirr.2 _ S.isClosed_topologicalClosure (fun g w hw => ?_)).resolve_left ?_
    · exact Submodule.topologicalClosure_mem_invtSubmodule (f := π.action g) (hS g) hw
    · intro h
      have hx' : x ∈ S.topologicalClosure := S.le_topologicalClosure (self_mem_orbitSpan ρ x)
      rw [h] at hx'
      exact hx hx'
  have hf : FiniteDimensional ℂ (S.map P.toLinearMap) :=
    Submodule.finiteDimensional_of_le (S₂ := P.range) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
  have H := S.topologicalClosure_map P
  rw [he, (S.map P.toLinearMap).closed_of_finiteDimensional.submodule_topologicalClosure_eq] at H
  exact H (show P y ∈ (⊤ : Submodule ℂ π.Space).map P.toLinearMap from ⟨y,trivial,rfl⟩)

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (R : RealReductiveGroup A G)
    (ℓ : π.Space →L[ℂ] ℂ)

/-- Coefficients on the zero group with fixed functional and varying vector. -/
def zeroCoefficient : π.Space →ₗ[ℂ] (R.zeroGroup → ℂ) :=
  LinearMap.pi fun g => ℓ.toLinearMap.comp (π.action (g : G)).toLinearMap

local notation "Kc" => R.maximalCompact
local notation "T" => zeroCoefficient π R ℓ
local notation "X" => hilbertGKModule R π
local notation "ι₀" => hcIncl R π

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [SFinite μ] [μ.IsMulRightInvariant]
    (ν : Measure R.maximalCompact) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [T2Space G] in
private theorem average_bound (h₀ : R.zeroGroup = ⊤) (x : π.Space) (b : G)
    (a : C(Kc, ℂ)) {p : ℝ} (hp : 2 < p)
    (hx : MemLp (T x) (.ofReal p) μ)
    (hy : MemLp (T (average Kc ν π a (π.action b x))) (.ofReal p) μ) :
    lpNorm (T (average Kc ν π a (π.action b x))) (.ofReal p) μ ≤ ‖a‖ * lpNorm (T x) (.ofReal p) μ := by
  let d : Kc → R.zeroGroup := fun k => ⟨(k : G) * b, by rw [h₀]; trivial⟩
  have hd : Continuous d := (continuous_subtype_val.mul continuous_const).subtype_mk _
  have ht : Continuous (T x) := ℓ.continuous.comp
    (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  let : SecondCountableTopology R.zeroGroup := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableMul₂ R.zeroGroup := ⟨continuous_mul.measurable⟩
  apply lpNorm_le_of_rightAverage ν d hd.measurable (by linarith : 1 ≤ p) ht.measurable hx hy
    (norm_nonneg _)
  intro g
  let L := ℓ.comp (π.action (g : G))
  have hi : Integrable (fun k : Kc => a k • π.action (k : G) (π.action b x)) ν :=
    integrable_compactWeightedOrbit ν π.action π.continuous_action
      ⟨Subtype.val, continuous_subtype_val⟩ a _
  change ‖L (average Kc ν π a (π.action b x))‖ ≤ _
  rw [average_apply, ← L.integral_comp_comm hi, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hc : Continuous (fun k => ‖a‖ * ‖T x (g * d k)‖) :=
    continuous_const.mul (ht.comp (continuous_const.mul hd)).norm
  apply integral_mono (L.integrable_comp hi).norm
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro k
  dsimp only
  rw [map_smul, norm_smul]
  have he : T x (g * d k) = L (π.action (k : G) (π.action b x)) := by
    change ℓ (π.action ((g : G) * ((k : G) * b)) x) = _
    rw [map_mul, map_mul]
    rfl
  rw [he]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm k) (norm_nonneg _)

include ν in
/-- Uniform domination of all compact-finite coefficients with a fixed left
functional by the coefficient of an arbitrary nonzero compact-finite vector. -/
theorem exists_lpNorm_le (h₀ : R.zeroGroup = ⊤)
    (hadm : IsAdmissibleLC π.action Kc) (hirr : IsTopologicallyIrreducibleLC π.action)
    (hmem : ∀ x : (X).Space, ∀ p : ℝ, 2 < p → MemLp (T (ι₀ x)) (.ofReal p) μ)
    (x : (X).Space) (hx : x ≠ 0) (y : (X).Space) :
    ∃ C : ℝ, ∀ p : ℝ, 2 < p → lpNorm (T (ι₀ y)) (.ofReal p) μ ≤ C * lpNorm (T (ι₀ x)) (.ofReal p) μ := by
  obtain ⟨a,ha,hay⟩ := exists_average_eq_self ν π y
  let P := average Kc ν π a
  let : FiniteDimensional ℂ P.range := finite_average Kc ν π hadm ha
  have hx' : ι₀ x ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨z,hz,he⟩ := exists_orbitSpan_image π hirr P (ι₀ x) hx' (ι₀ y)
  have hm (w : π.Space) (p : ℝ) (hp : 2 < p) : MemLp (T (P w)) (.ofReal p) μ :=
    hmem ((wordCompression ν π hadm ha).i (P.rangeRestrict w)) p hp
  rw [← show P z = ι₀ y from he.trans hay]
  clear he
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    exact ⟨‖a‖, fun p hp => average_bound π R ℓ μ ν h₀ (ι₀ x) b a hp (hmem x p hp) (hm _ p hp)⟩
  | zero => exact ⟨0, fun p _ => by simp⟩
  | add s t _ _ ihs iht =>
    obtain ⟨C,hC⟩ := ihs
    obtain ⟨D,hD⟩ := iht
    refine ⟨C+D, fun p hp => ?_⟩
    rw [map_add, map_add, add_mul]
    have hp' : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (lpNorm_add_le (hm s p hp) hp').trans (add_le_add (hC p hp) (hD p hp))
  | smul c s _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖c‖ * C, fun p hp => ?_⟩
    rw [map_smul, map_smul, lpNorm_const_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)

end Langlands.RealReductive.CompactCompression
