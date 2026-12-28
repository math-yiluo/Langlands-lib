import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticComparison
import Langlands.Endoscopy.EllipticSL2.RealConeStable

/-! # Fixed quadratic Hecke coefficients and central signs -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
attribute [local instance] quadraticNumberField
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {S T : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  [Fact (¬ IsSquare d)] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (ξ : HeckeCharacter (Extension d)) [Fintype I] [Fintype H] [DecidableEq J]
  (π : H → J) (x : H → (Extension d)ˣ) (c : H → LocalRow d W →₀ ℂ)
  {U : Set (Scalars T)} (hU : U ∈ 𝓝 (finiteScalars T 1))

def quadraticTotals (w : LocalRow d W) :=
  collect π fun k => c k w / (quadraticComplement r d ξ (x k) : ℂ)

include hU in
theorem quadraticTotals_fixed_iff [Nonempty I] :
    (∀ b : H → Kˣ, (∀ k, finiteScalars T (b k) ∈ U) →
      quadraticTotals r ξ π (fun k => x k * scalarUnits d (b k)) c =
        quadraticTotals r ξ π x c) ↔
      c = 0 ∨ ∀ i (t : ℝˣ), quadraticReal r d ξ i (scalarUnits _ t) = 1 := by
  classical
  constructor
  · intro hall
    by_cases hc : c = 0
    · exact Or.inl hc
    right
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
    obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hk
    change c k w ≠ 0 at hw
    apply (quadraticComplement_window_iff r d ξ hU).mp
    intro a ha
    let b := Function.update (1 : H → Kˣ) k a
    have hb (l : H) : finiteScalars T (b l) ∈ U := by
      by_cases hl : l = k
      · simpa [b, hl] using ha
      · simpa [b, hl] using mem_of_mem_nhds hU
    have he := congrFun (congrFun (hall b hb) w) (π k)
    unfold quadraticTotals collect at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem k (by simp) (fun l _ hl => by simp [b, hl]),
      sub_eq_zero] at he
    dsimp only at he
    rw [show b k = a from Function.update_self ..,
      div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)] at he
    have h : quadraticComplement r d ξ (x k * scalarUnits d a) =
        quadraticComplement r d ξ (x k) := Units.ext (mul_left_cancel₀ hw he.symm)
    rwa [quadraticComplement_mul, mul_eq_left] at h
  · rintro (rfl | h) b _
    · funext w j
      simp [quadraticTotals, collect]
    · funext w
      unfold quadraticTotals
      simp only [quadraticComplement_mul, (quadraticComplement_scalar_iff r d ξ).mpr h, mul_one]

variable {z : J → Points (radicands r d)} (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))
  (η : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)
  (hη : ∀ i y, η i (hilbertMap _ y) = quadraticReal r d ξ i y)

include hx hη in
theorem quadraticTotals_of_descent (w : LocalRow d W) (j : J) :
    quadraticTotals r ξ π x c w j =
      collect π (fun k => c k w) j * ((∏ i, η i (z j i) : ℂˣ) : ℂ) := by
  unfold quadraticTotals collect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  rw [quadraticComplement_of_descent r d ξ η hη, hx, (Finset.mem_filter.mp hk).2,
    Units.val_inv_eq_inv_val, div_inv_eq_mul]

variable (hz : ∀ j i, (z j i).val.val.im = 0)

omit [Fact (¬ IsSquare d)] [∀ i, Fact (¬ IsSquare (radicands r d i))] [DecidableEq J] in
include hz in
theorem central_product_sq (j : J) : (∏ i, η i (z j i)) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have he : z j i * z j i = 1 := by
    simpa only [inv_central (hz j i)] using inv_mul_cancel (z j i)
  rw [← map_pow, sq, he, map_one]

variable [Nonempty I] [DecidableEq I] [Fintype J] (A : Measures hz)
  (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i y h, CompatibleOrbits (μ i) (dt i) (ν i y h))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i y, rootParameter (χ i) y * θ i (hilbertMap (radicands r d i) y) = 1)
  (X : globalSamples r S d W → (Extension d)ˣ)
  (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

include hW hinj hx hu hν hχ hθ hX in
theorem quadratic_auxiliary_iff (Q : Row d W → ℂˣ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
      (smoothQuadraticReal r d ξ) χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x) (smoothQuadraticReal r d ξ)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (quadraticTotals r ξ π x c w) := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  have hσ (v : globalSamples r S d W) :
      project (genuine _) (roots ((principalPairs r ∘ X) v)) = v.val :=
    (principalPairs_project r (X v)).trans (hX v)
  have he (y : (Extension d)ˣ) : character (quadraticReal r d ξ) (principalPairs r y) =
      (quadraticComplement r d ξ y)⁻¹ := eq_inv_of_mul_eq_one_right (quadratic_product r d ξ y)
  rw [finite_auxiliary_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ X) (principalPairs r ∘ x) hσ hb (smoothQuadraticReal r d ξ) χ θ s hχ hθ Q]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one, he,
    Units.val_inv_eq_inv_val, quadraticTotals, div_eq_mul_inv]

variable [∀ i, (dt i).IsHaarMeasure]

include hU hW hinj hx hu hν hχ hθ hX in
theorem fixed_quadratic_iff :
    (∀ b : H → Kˣ, (∀ k, finiteScalars T (b k) ∈ U) → ∃ Q : Row d W → ℂˣ,
      Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
        (smoothQuadraticReal r d ξ) χ θ s)
        (finiteAuxiliaryValues r hz A p c
          (principalPairs r ∘ fun k => x k * scalarUnits d (b k)) (smoothQuadraticReal r d ξ))) ↔
      (∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (quadraticTotals r ξ π x c w)) ∧
      (c = 0 ∨ ∀ i (v : ℝˣ), quadraticReal r d ξ i (scalarUnits _ v) = 1) := by
  have hy (b : H → Kˣ) (k : H) :
      atReal r (hilbertMap d (x k * scalarUnits d (b k))) = z (π k) := by
    rw [map_mul, hilbertMap_scalarUnits, mul_one, hx]
  rw [← quadraticTotals_fixed_iff r ξ π x c hU]
  constructor
  · intro hall
    have hp (b : H → Kˣ) (hb : ∀ k, finiteScalars T (b k) ∈ U) :
        ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
          (quadraticTotals r ξ π (fun k => x k * scalarUnits d (b k)) c w) := by
      obtain ⟨Q, hQ⟩ := hall b hb
      exact (quadratic_auxiliary_iff r ξ π _ c (hy b) hz A hW hinj μ dt a t ν hu hν
        χ θ s hχ hθ X hX p Q).mp hQ
    have hbase := hp 1 (fun _ => mem_of_mem_nhds hU)
    simp only [Pi.one_apply, map_one, mul_one] at hbase
    refine ⟨hbase, fun b hb => ?_⟩
    funext w
    exact weights_injective hz A (fun i => real_factor_ne_zero (μ i) (dt i) (t i) (a i))
      ((hp b hb w).symm.trans (hbase w))
  · rintro ⟨hp, he⟩ b hb
    refine ⟨1, (quadratic_auxiliary_iff r ξ π _ c (hy b) hz A hW hinj μ dt a t ν hu hν
      χ θ s hχ hθ X hX p 1).mpr ?_⟩
    rw [he b hb]
    exact hp

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
