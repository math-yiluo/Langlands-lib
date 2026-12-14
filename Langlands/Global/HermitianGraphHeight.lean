import Langlands.Global.HermitianHeightPacking
import Langlands.Global.HermitianTracePhase

/-! # Short rational vectors on graphs of symmetric frequencies -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Module Set NumberField
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private def graphFiber (x : B) : Submodule ℚ B :=
  (rationalLevels σ).map (LinearMap.mulLeft ℚ x)

private theorem graphFiber_symm (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    {x y : B} (hy : y ≠ 0) (h : y ∈ graphFiber σ x) : x ∈ graphFiber σ y := by
  obtain ⟨t, ht, he⟩ := h
  change x * t = y at he
  have ht' : t ≠ 0 := by rintro rfl; simp [← he] at hy
  obtain ⟨u, rfl⟩ := hdiv t ht'
  have hu : σ.units u = u := Units.ext (sub_eq_zero.mp ht)
  refine ⟨↑u⁻¹, ?_, ?_⟩
  · apply sub_eq_zero.mpr
    exact congrArg Units.val ((σ.units_inv u).trans (congrArg Inv.inv hu))
  · change y * ↑u⁻¹ = x
    rw [← he, mul_assoc, Units.mul_inv, mul_one]

variable [Module.Finite ℚ B]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf

variable (U : _root_.AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] B))

/-- The nonzero rational vectors satisfying both local height bounds. -/
def graphBox (R : ℝ) : Set B :=
  {x | x ≠ 0 ∧ ‖(1 : ℝ) ⊗ₜ[ℚ] x‖ ≤ R ∧ (1 : Af) ⊗ₜ[ℚ] x ∈ U}

theorem finite_graphBox (hU : IsCompact (U : Set Bf)) (R : ℝ) : (graphBox (B := B) U R).Finite := by
  let : ProperSpace A := FiniteDimensional.proper ℝ A
  refine (finite_rational_levels (isCompact_closedBall (0 : A) R) hU).subset ?_
  intro x hx
  exact ⟨by simpa [Metric.mem_closedBall] using hx.2.1, hx.2.2⟩

/-- A positive real separation scale for rational vectors in a compact finite box. -/
theorem exists_graph_gap (hU : IsCompact (U : Set Bf)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : B, x ≠ 0 → (1 : Af) ⊗ₜ[ℚ] x ∈ U → δ ≤ ‖(1 : ℝ) ⊗ₜ[ℚ] x‖ := by
  let p : B → A := fun x => (1 : ℝ) ⊗ₜ[ℚ] x
  have hz : (0 : A) ∉ p '' graphBox (B := B) U 1 := by
    rintro ⟨x, hx, he⟩
    exact hx.1 (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
      (he.trans (TensorProduct.tmul_zero _ _).symm))
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp
    (((finite_graphBox (B := B) U hU 1).image p).isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨min δ 1, lt_min hd zero_lt_one, fun x hx hu => ?_⟩
  by_contra! h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  exact hs (show p x ∈ Metric.ball 0 δ by simpa [Metric.mem_ball, p] using h₁)
    ⟨x, ⟨hx, h₂.le, hu⟩, rfl⟩

/-- A graph vector with both coordinates in the same height box. -/
def HasShortGraphVector (R : ℝ) (t : symmetricFrequency σ) : Prop :=
  ∃ x ∈ graphBox (B := B) U R, x * (t.val : B) ∈ graphBox (B := B) U R

variable [IsSimpleRing B]

private theorem graphFiber_dim (hσ : σ.IsSecondKind) (x : B) :
    finrank ℝ ((graphFiber σ x).baseChange ℝ) ≤ finrank ℝ σ.realSkew := by
  let P := graphFiber σ x
  let b := ((finBasis ℚ P).baseChange ℝ).map (Submodule.toBaseChange.toLinearEquiv ℝ P)
  let c := ((finBasis ℚ σ.rationalSkew).baseChange ℝ).map
    (Submodule.toBaseChange.toLinearEquiv ℝ σ.rationalSkew)
  rw [← σ.rationalSkew_baseChange_real, finrank_eq_card_basis b, finrank_eq_card_basis c,
    Fintype.card_fin, Fintype.card_fin, ← finrank_rationalLevels σ hσ]
  exact Submodule.finrank_map_le _ _

/-- Each symmetric frequency with a short vector is determined by one of the
incidences in the real packing estimate. -/
theorem card_shortGraphVectors_le (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (hU : IsCompact (U : Set Bf)) {δ r : ℝ} (hδ : 0 < δ) (hr : 1 ≤ r)
    (hgap : ∀ x : B, x ≠ 0 → (1 : Af) ⊗ₜ[ℚ] x ∈ U → δ ≤ ‖(1 : ℝ) ⊗ₜ[ℚ] x‖)
    (F : Finset (symmetricFrequency σ)) (hF : ∀ t ∈ F, HasShortGraphVector σ U (δ * r ^ 3) t) :
    (F.card : ℝ) ≤ (3 ^ (4 * finrank ℝ σ.realSkew) + 3 ^ (3 * finrank ℝ σ.realSkew)) *
      r ^ (8 * finrank ℝ σ.realSkew) := by
  classical
  let s := (finite_graphBox U hU (δ * r ^ 3)).toFinset
  let t := (finite_graphBox U hU (δ * r)).toFinset
  let p : B → A := fun x => (1 : ℝ) ⊗ₜ[ℚ] x
  let rel : B → B → Prop := fun x y => y ∈ graphFiber σ x
  have hs (x) : x ∈ s ↔ x ∈ graphBox U (δ * r ^ 3) := Set.Finite.mem_toFinset _
  have ht (x) : x ∈ t ↔ x ∈ graphBox U (δ * r) := Set.Finite.mem_toFinset _
  have sub : t ⊆ s := by
    intro x hx
    obtain ⟨hx₀, hx₁, hx₂⟩ := (ht x).mp hx
    exact (hs x).mpr ⟨hx₀, hx₁.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hr (by decide)) hδ.le), hx₂⟩
  have sym : ∀ x ∈ s, ∀ y ∈ s, rel x y → rel y x := fun _ _ y hy =>
    graphFiber_symm σ hdiv ((hs y).mp hy).1
  have sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖p i - p j‖ := by
    intro i hi j hj hij
    simp only [p, ← TensorProduct.tmul_sub]
    apply hgap _ (sub_ne_zero.mpr hij)
    rw [TensorProduct.tmul_sub]
    exact U.sub_mem ((hs i).mp hi).2.2 ((hs j).mp hj).2.2
  have close : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, rel x y → rel x z → y ≠ z →
      ‖p y - p z‖ < δ * r → ∃ w ∈ t, rel x w := by
    intro x _ y hy z hz hxy hxz hyz h
    refine ⟨y - z, (ht _).mpr ⟨sub_ne_zero.mpr hyz, ?_, ?_⟩,
      (graphFiber σ x).sub_mem hxy hxz⟩
    · rw [TensorProduct.tmul_sub]
      exact h.le
    · rw [TensorProduct.tmul_sub]
      exact U.sub_mem ((hs y).mp hy).2.2 ((hs z).mp hz).2.2
  have hp := card_relatedPairs_height s t rel p (fun x => (graphFiber σ x).baseChange ℝ)
    (finrank_real_eq_twice_skew σ hσ) (fun x _ => graphFiber_dim σ hσ x)
    (fun _ _ _ _ h => Submodule.tmul_mem_baseChange_of_mem 1 h) sub sym hδ hr
    (fun i hi => ((hs i).mp hi).2.1) (fun i hi => ((ht i).mp hi).2.1) sep close
  choose! x hx hy using hF
  let q := fun u : symmetricFrequency σ => (x u, x u * (u.val : B))
  have hq : Set.MapsTo q (F : Set _) (relatedPairs s rel : Set _) := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(hs _).mpr (hx u hu), (hs _).mpr (hy u hu)⟩, ?_⟩
    exact ⟨u.val, sub_eq_zero.mpr u.property, rfl⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn q hq ?_)) hp
  intro u hu v _ huv
  have h₁ : x u = x v := congrArg Prod.fst huv
  have h₂ : x u * (u.val : B) = x v * (v.val : B) := congrArg Prod.snd huv
  rw [← h₁] at h₂
  exact Subtype.ext (Units.ext ((hdiv _ (hx u hu).1).mul_right_inj.mp h₂))

end Langlands.Global.WeilSiegel
