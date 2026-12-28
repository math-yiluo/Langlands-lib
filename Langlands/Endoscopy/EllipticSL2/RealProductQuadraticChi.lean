import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticDescent
import Langlands.Endoscopy.EllipticSL2.RealProductFiniteSampling
import Langlands.Endoscopy.EllipticSL2.CentralTranslation

/-! # Detecting the squared χ-data comparison on principal lifts -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (d : K) [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (ξ : HeckeCharacter (Extension d))
  (hχ : ∀ i, IsChi (radicands r d i) (quadraticReal r d ξ i))

/-- Inverse restriction of the oriented component to the local norm-one torus. -/
def quadraticTorus (i : I) : Torus (radicands r d i) →ₜ* ℂˣ where
  toMonoidHom := inverseRestriction (quadraticReal r d ξ i)
  continuous_toFun := (((auxiliaryCharacter_smooth_iff _).mp
    (smoothQuadraticReal r d ξ i)).comp (torus_val_continuous _)).inv

include hχ in
theorem quadraticTorus_parameter (i : I) (y : (Extension (radicands r d i))ˣ) :
    rootParameter (quadraticReal r d ξ i) y * quadraticTorus r d ξ i (hilbertMap _ y) = 1 :=
  ((hχ i).comparison_iff (quadraticTorus r d ξ i).toMonoidHom).mpr rfl y

include hχ in
theorem quadraticTorus_minusOne (i : I) :
    quadraticTorus r d ξ i (torusMinusOne _) = -1 := by
  have he : scalarUnits (radicands r d i) (-1) = -1 := by
    apply Units.ext
    rw [scalarUnits_val, Units.val_neg, Units.val_one, map_neg, map_one,
      Units.val_neg, Units.val_one]
  have h : quadraticReal r d ξ i (-1) = -1 := by
    apply Units.ext
    rw [← he, hχ i, ← normWeight_unit, Units.val_neg, Units.val_one, weight_neg_one,
      Units.val_neg, Units.val_one]
  change (quadraticReal r d ξ i (-1))⁻¹ = -1
  rw [h]
  simp

variable [Fintype I]

include hχ in
theorem quadraticComplement_sq (x : (Extension d)ˣ) :
    quadraticComplement r d ξ x ^ 2 =
      ∏ i, quadraticTorus r d ξ i (atReal r (hilbertMap d x) i) := by
  rw [quadraticComplement_eq, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := eq_inv_of_mul_eq_one_right
    (quadraticTorus_parameter r d ξ hχ i (extendUnit (embedding r i) d x))
  refine he.symm.trans ?_
  exact congrArg (quadraticTorus r d ξ i) (mapTorus_hilbertMap (embedding r i) x).symm

variable [Nonempty I] {S T : Finset (FinitePlace K)}
  {U : Set (Scalars T)} (hU : U ∈ 𝓝 (finiteScalars T 1))

omit [Fintype I] in
include hχ in
theorem quadraticChi_nontrivial :
    ¬ ∀ i (t : ℝˣ), quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  intro h
  let i := Classical.choice (inferInstance : Nonempty I)
  have he := (hχ i) (-1)
  rw [h, Units.val_one, ← normWeight_unit, Units.val_neg, Units.val_one, weight_neg_one] at he
  norm_num at he

include hχ hU in
theorem quadraticChi_flip :
    ∃ a : Kˣ, finiteScalars T a ∈ U ∧ quadraticComplement r d ξ (scalarUnits d a) = -1 := by
  have hn := mt (quadraticComplement_window_iff r d ξ hU).mp
    (quadraticChi_nontrivial r d ξ hχ)
  push Not at hn
  obtain ⟨a, ha, hne⟩ := hn
  refine ⟨a, ha, (Units.sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left hne⟩
  rw [quadraticComplement_sq r d ξ hχ, hilbertMap_scalarUnits, one_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  change quadraticTorus r d ξ i (mapTorus (embedding r i) d 1) = 1
  rw [map_one]
  exact map_one (quadraticTorus r d ξ i)

include hχ hU in
theorem quadraticChi_values (x : (Extension d)ˣ) :
    (fun a => quadraticComplement r d ξ (x * scalarUnits d a)) ''
      {a | finiteScalars T a ∈ U} =
        {quadraticComplement r d ξ x, -quadraticComplement r d ξ x} := by
  ext z
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, _, rfl⟩
    apply Units.sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [quadraticComplement_sq r d ξ hχ, quadraticComplement_sq r d ξ hχ x,
      map_mul, hilbertMap_scalarUnits, mul_one]
  · rintro (rfl | rfl)
    · exact ⟨1, show finiteScalars T 1 ∈ U from mem_of_mem_nhds hU, by simp⟩
    · obtain ⟨a, ha, he⟩ := quadraticChi_flip r d ξ hχ hU
      exact ⟨a, ha, by simp [quadraticComplement_mul, he]⟩

include hχ hU in
theorem quadraticChi_no_unsquared (x : (Extension d)ˣ)
    (f : Points (radicands r d) → ℂˣ) :
    ¬ ∀ a : Kˣ, finiteScalars T a ∈ U →
      quadraticComplement r d ξ (x * scalarUnits d a) =
        f (atReal r (hilbertMap d (x * scalarUnits d a))) := by
  intro hall
  apply quadraticChi_nontrivial r d ξ hχ
  apply (quadraticComplement_window_iff r d ξ hU).mp
  intro a ha
  have he := hall a ha
  have h1 := hall 1 (mem_of_mem_nhds hU)
  rw [map_one, mul_one] at h1
  rwa [map_mul, hilbertMap_scalarUnits, mul_one, ← h1, quadraticComplement_mul,
    mul_eq_left] at he

variable {W : Set (Coordinates S)} (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w))
  (X : globalSamples r S d W → (Extension d)ˣ)
  (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)

include hχ hW hX in
/-- One section on regular samples in a single finite window detects every
continuous local comparison character. -/
theorem quadraticChi_comparison_iff (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) :
    (∀ v, quadraticComplement r d ξ (X v) ^ 2 = ∏ i, θ i (v.val i)) ↔
      θ = quadraticTorus r d ξ := by
  classical
  have he (v) : quadraticComplement r d ξ (X v) ^ 2 =
      ∏ i, quadraticTorus r d ξ i (v.val i) := by
    rw [quadraticComplement_sq r d ξ hχ, hX]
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

include hχ hW hX in
/-- Even with one chosen lift per sample, no continuous local character
family gives the unsquared complementary product. -/
theorem quadraticChi_no_unsquared_section (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) :
    ¬ ∀ v, quadraticComplement r d ξ (X v) = ∏ i, θ i (v.val i) := by
  intro h
  have he := (quadraticChi_comparison_iff r d ξ hχ w hW X hX (fun i => θ i ^ 2)).mp
    (fun v => by rw [h, ← Finset.prod_pow]; simp only [ContinuousMonoidHom.pow_apply])
  let i := Classical.choice (inferInstance : Nonempty I)
  have hm := quadraticTorus_minusOne r d ξ hχ i
  rw [← congrFun he i, ContinuousMonoidHom.pow_apply, ← map_pow, torusMinusOne_sq, map_one] at hm
  have hval := congrArg Units.val hm
  norm_num at hval

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
