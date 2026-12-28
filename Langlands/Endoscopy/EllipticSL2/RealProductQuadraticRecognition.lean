import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticChi

/-! # Recognizing the real χ-data restriction from principal lifts -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section Local

variable {e : ℝ} [Fact (¬ IsSquare e)] {η : (Extension e)ˣ →* ℂˣ}

omit [Fact (¬ IsSquare e)] in
theorem realScalar_sq_iff :
    (∀ t : ℝˣ, η (scalarUnits e t) ^ 2 = 1) ↔
      ∀ t : ℝˣ, 0 < t.val → η (scalarUnits e t) = 1 := by
  constructor
  · intro h t ht
    obtain ⟨x, hx⟩ := Real.isSquare_iff.mpr ht.le
    have hx0 : x ≠ 0 := fun h0 => t.ne_zero (by simp [hx, h0])
    have he : t = (Units.mk0 x hx0) ^ 2 := Units.ext (by simpa [sq] using hx)
    rw [he, map_pow, map_pow, h]
  · intro h t
    rw [← map_pow, ← map_pow]
    exact h _ (by rw [Units.val_pow_eq_pow_val]; exact sq_pos_of_ne_zero t.ne_zero)

theorem realScalar_parameter
    (hp : ∀ t : ℝˣ, 0 < t.val → η (scalarUnits e t) = 1) (y : (Extension e)ˣ) :
    η y ^ 2 = η (hilbertMap e y).val := by
  have hn : 0 < (Units.map (Algebra.norm ℝ (S := Extension e)) y).val := by
    rw [← Units.mem_posSubgroup, ← real_norm_range e]
    exact ⟨y, rfl⟩
  have he : y * star y = scalarUnits e (Units.map (Algebra.norm ℝ (S := Extension e)) y) := by
    apply Units.ext
    change y.val * star y.val = algebraMap ℝ (Extension e) (Algebra.norm ℝ y.val)
    rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hc : η (star y) = (η y)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, mul_comm, ← map_mul, he]
    exact hp _ hn
  change η y ^ 2 = η (y / star y)
  rw [map_div, hc, div_inv_eq_mul, sq]

theorem realScalar_isChi
    (hp : ∀ t : ℝˣ, 0 < t.val → η (scalarUnits e t) = 1)
    (hm : inverseRestriction η (torusMinusOne e) = -1) : IsChi e η := by
  have hm' : η (scalarUnits e (-1)) = -1 := by
    have he : scalarUnits e (-1) = -1 := by
      apply Units.ext
      rw [scalarUnits_val, Units.val_neg, Units.val_one, map_neg, map_one,
        Units.val_neg, Units.val_one]
    change (η (-1))⁻¹ = -1 at hm
    rw [he, ← inv_inv (η (-1)), hm]
    simp
  intro t
  rw [(localStatement.2.1 e).2]
  rcases lt_or_gt_of_ne t.ne_zero with ht | ht
  · have h : η (scalarUnits e t) = -1 := by
      calc
        _ = η (scalarUnits e ((-1) * (-t))) := by simp
        _ = -1 := by
          rw [map_mul, map_mul, hm', hp _ (by rw [Units.val_neg]; exact neg_pos.mpr ht), mul_one]
    rw [ite_eq_right ht.not_gt, h, Units.val_neg, Units.val_one]
  · rw [ite_eq_left ht, hp t ht, Units.val_one]

end Local

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (ξ : HeckeCharacter (Extension d)) [Fintype I]

omit [Fintype I] in
theorem quadraticTorus_of_positive (i : I)
    (hp : ∀ t : ℝˣ, 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1)
    (y : (Extension (radicands r d i))ˣ) :
    (quadraticReal r d ξ i y ^ 2)⁻¹ = quadraticTorus r d ξ i (hilbertMap _ y) :=
  congrArg Inv.inv (realScalar_parameter hp y)

theorem quadraticComplement_sq_of_positive
    (hp : ∀ i (t : ℝˣ), 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1)
    (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x ^ 2 =
      ∏ i, quadraticTorus r d ξ i (atReal r (hilbertMap d x) i) := by
  rw [quadraticComplement_eq, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (quadraticTorus_of_positive r d ξ i (hp i) (extendUnit (embedding r i) d x)).trans ?_
  exact congrArg (quadraticTorus r d ξ i) (mapTorus_hilbertMap (embedding r i) x).symm

variable [Nonempty I] {S T : Finset (FinitePlace K)}

/-- Testing the square on a single fibre, with a joint finite constraint on scalars. -/
theorem quadraticComplement_sq_window_iff {U : Set (Scalars T)}
    (hU : U ∈ 𝓝 (finiteScalars T 1)) (x : (Extension d)ˣ) :
    (∀ a : Kˣ, finiteScalars T a ∈ U →
      quadraticComplement r d ξ (x * scalarUnits d a) ^ 2 = quadraticComplement r d ξ x ^ 2) ↔
      ∀ i (t : ℝˣ), 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  classical
  constructor
  · intro h i
    apply realScalar_sq_iff.mp
    intro t
    have he : (fun t => quadraticScalarProduct r d ξ t ^ 2) = fun _ => 1 := by
      apply (dense_realScalars r hU).equalizer
        ((continuous_quadraticScalarProduct r d ξ).pow 2) continuous_const
      funext a
      have ha := h a.val a.property
      rwa [quadraticComplement_mul, mul_pow, mul_eq_left, quadraticComplement_scalar,
        inv_pow, inv_eq_one] at ha
    let u : I → ℝˣ := fun j => if j = i then t else 1
    have hu := congrFun he u
    unfold quadraticScalarProduct at hu
    rw [Finset.prod_eq_single i] at hu
    · simpa [u] using hu
    · intro j _ hji
      simp [u, hji]
    · simp
  · intro hp a _
    rw [quadraticComplement_sq_of_positive r d ξ hp, quadraticComplement_sq_of_positive r d ξ hp x,
      map_mul, hilbertMap_scalarUnits, mul_one]

variable {W : Set (Coordinates S)} (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w))
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)

/-- The squared comparison on every principal lift of every sampled real point. -/
def QuadraticSampleComparison (W : Set (Coordinates S))
    (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) : Prop :=
  ∀ (v : globalSamples r S d W) (x : (Extension d)ˣ), atReal r (hilbertMap d x) = v.val →
    quadraticComplement r d ξ x ^ 2 = ∏ i, θ i (v.val i)

include hW in
/-- Once positive scalars are killed, choosing a single lift per sample suffices. -/
theorem quadraticPositive_section_iff
    (hp : ∀ i (t : ℝˣ), 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1)
    (X : globalSamples r S d W → (Extension d)ˣ)
    (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val) :
    (∀ v, quadraticComplement r d ξ (X v) ^ 2 = ∏ i, θ i (v.val i)) ↔
      θ = quadraticTorus r d ξ := by
  classical
  have he (v) : quadraticComplement r d ξ (X v) ^ 2 =
      ∏ i, quadraticTorus r d ξ i (v.val i) := by
    rw [quadraticComplement_sq_of_positive r d ξ hp, hX]
  refine ⟨fun hall => ?_, by rintro rfl; exact he⟩
  have hprod : (fun y : Points (radicands r d) => ∏ i, θ i (y i)) =
      fun y => ∏ i, quadraticTorus r d ξ i (y i) := by
    apply (dense_globalSamples_of_local r w hW).denseRange_val.equalizer
      (continuous_finsetProd _ fun i _ => (θ i).continuous.comp (continuous_apply i))
      (continuous_finsetProd _ fun i _ =>
        (quadraticTorus r d ξ i).continuous.comp (continuous_apply i))
    funext v
    exact (hall v).symm.trans (he v)
  funext i
  apply DFunLike.ext
  intro z
  let u : Points (radicands r d) := Function.update 1 i z
  have hu := congrFun hprod u
  rw [Finset.prod_eq_single i, Finset.prod_eq_single i] at hu
  · simpa [u] using hu
  · intro j _ hji
    simp [u, hji]
  · simp
  · intro j _ hji
    simp [u, hji]
  · simp

include hW in
theorem quadraticSampleComparison_iff :
    QuadraticSampleComparison r d ξ W θ ↔
      (∀ i (t : ℝˣ), 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1) ∧
        θ = quadraticTorus r d ξ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (dense_globalSamples_of_local r w hW).nonempty
    let v : globalSamples r S d W := ⟨y, hy⟩
    obtain ⟨x, hx⟩ := exists_sample_unit r v
    have hp : ∀ i (t : ℝˣ), 0 < t.val → quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
      apply (quadraticComplement_sq_window_iff r d ξ
        (T := ∅) (U := Set.univ) Filter.univ_mem x).mp
      intro a _
      rw [h v x hx]
      exact h v _ (by rw [map_mul, hilbertMap_scalarUnits, mul_one, hx])
    exact ⟨hp, (quadraticPositive_section_iff r d ξ w hW θ hp (sampleUnit r)
      (fun u => (exists_sample_unit r u).choose_spec)).mp
        (fun u => h u _ (exists_sample_unit r u).choose_spec)⟩
  · rintro ⟨hp, rfl⟩ v x hx
    rw [quadraticComplement_sq_of_positive r d ξ hp, hx]

include hW in
/-- A section and a single scalar test recover the comparison on all lifts. -/
theorem quadraticSampleComparison_section_iff
    (X : globalSamples r S d W → (Extension d)ˣ)
    (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
    (v₀ : globalSamples r S d W) {U : Set (Scalars T)} (hU : U ∈ 𝓝 (finiteScalars T 1)) :
    QuadraticSampleComparison r d ξ W θ ↔
      (∀ v, quadraticComplement r d ξ (X v) ^ 2 = ∏ i, θ i (v.val i)) ∧
      ∀ a : Kˣ, finiteScalars T a ∈ U →
        quadraticComplement r d ξ (X v₀ * scalarUnits d a) ^ 2 =
          quadraticComplement r d ξ (X v₀) ^ 2 := by
  rw [quadraticSampleComparison_iff r d ξ w hW, quadraticComplement_sq_window_iff r d ξ hU,
    and_comm (a := ∀ v, quadraticComplement r d ξ (X v) ^ 2 = ∏ i, θ i (v.val i))]
  exact and_congr_right fun hp => (quadraticPositive_section_iff r d ξ w hW θ hp X hX).symm

include hW in
/-- At each chosen real place the central value distinguishes the χ-data restriction
from the trivial restriction. -/
theorem quadraticChi_recognition_iff :
    (QuadraticSampleComparison r d ξ W θ ∧ ∀ i, θ i (torusMinusOne _) = -1) ↔
      (∀ i, IsChi (radicands r d i) (quadraticReal r d ξ i)) ∧ θ = quadraticTorus r d ξ := by
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨hp, rfl⟩ := (quadraticSampleComparison_iff r d ξ w hW θ).mp h
    exact ⟨fun i => realScalar_isChi (hp i) (hm i), rfl⟩
  · rintro ⟨hχ, rfl⟩
    refine ⟨?_, quadraticTorus_minusOne r d ξ hχ⟩
    intro v x hx
    rw [quadraticComplement_sq r d ξ hχ, hx]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
