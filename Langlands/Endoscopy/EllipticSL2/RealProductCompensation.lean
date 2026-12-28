import Langlands.Endoscopy.EllipticSL2.RealProductScalar

/-! # Compensation and variation of principal lifts in measured interpolation -/
noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  {d : K} (T : Finset (FinitePlace K))

/-- Vary each lift separately with its Hilbert image and its moduli on `T` fixed. -/
def principalFibre (x : H → (Extension d)ˣ) : Set (H → (Extension d)ˣ) :=
  {y | ∀ k, hilbertMap d (y k) = hilbertMap d (x k) ∧
    ∀ v ∈ T, finiteModulus (y k) v = finiteModulus (x k) v}

theorem mem_principalFibre (x : H → (Extension d)ˣ) : x ∈ principalFibre T x :=
  fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem scalarLift_full_ne (x : (Extension d)ˣ) :
    finiteProduct (scalarLift T x 1) ≠ finiteProduct x := by
  intro h
  have he : finiteProduct (scalarLift T x 0) = finiteProduct (scalarLift T x 1) := by
    rw [h, scalarLift, pow_zero, mul_one]
  rw [scalarLift, scalarLift, finiteProduct_mul, finiteProduct_mul] at he
  exact Nat.zero_ne_one (finiteProduct_scalarStep_injective T d (mul_left_cancel he))

theorem collect_constant_zero [DecidableEq J] [Fintype H] (π : H → J)
    (x : H → (Extension d)ˣ) (v : H → ℂ)
    (h : ∀ y ∈ principalFibre T x, (collect π fun k => v k / (finiteProduct (y k) : ℂ)) =
      (collect π fun k => v k / (finiteProduct (x k) : ℂ))) (k : H) : v k = 0 := by
  classical
  let y := Function.update x k (scalarLift T (x k) 1)
  have hy : y ∈ principalFibre T x := by
    intro l
    by_cases hl : l = k
    · subst l
      simp only [y, Function.update_self]
      exact ⟨scalarLift_hilbertMap T _ _, fun _ hv => scalarLift_finiteModulus T _ _ hv⟩
    · rw [show y l = x l from Function.update_of_ne hl ..]
      exact ⟨rfl, fun _ _ => rfl⟩
  have he := congrFun (h y hy) (π k)
  unfold collect at he
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (by simp) (fun l _ hl => by simp [y, hl]),
    sub_eq_zero, show y k = scalarLift T (x k) 1 from Function.update_self ..,
    div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)] at he
  by_contra hv
  exact scalarLift_full_ne T (x k) (Units.ext (mul_left_cancel₀ hv he.symm))

variable (r : I ↪ RealPlace K) [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (hr : Function.Surjective (fun i => (r i).val))
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

include hr in
theorem principal_character (x : (Extension d)ˣ) :
    character (fun i => modulus (radicands r d i)) (principalPairs r x) =
      (finiteProduct x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (principal_product r hr x)

variable [Nonempty I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]
  [Fact (¬ IsSquare d)] (hW : IsOpen W)
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) [∀ i, (dt i).IsHaarMeasure]
  (π : H → J) (x : H → (Extension d)ˣ)
  (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i y h, CompatibleOrbits (μ i) (dt i) (ν i y h))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i y, rootParameter (χ i) y * θ i (hilbertMap (radicands r d i) y) = 1)
  (Q : Row d W → ℂˣ)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (h : Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ sampleUnit r))
    (finiteGenuineValues r hz A p c (principalPairs r ∘ x)))

omit [∀ i, (dt i).IsHaarMeasure] in
include hr hW hinj hx hu hν hχ hθ in
theorem principal_auxiliary_iff :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ sampleUnit r)
      (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x) (smoothModulus r d)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w / (finiteProduct (x k) : ℂ)) := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  rw [finite_auxiliary_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ sampleUnit r) (principalPairs r ∘ x) (sampleUnit_project r) hb
    (smoothModulus r d) χ θ s hχ hθ Q]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one,
    principal_character r hr, Units.val_inv_eq_inv_val, div_eq_mul_inv]

include hr hW hinj hx hu hν hχ hθ h in
theorem principal_compensation_iff (b : H → LocalRow d W →₀ ℂ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ sampleUnit r)
      (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p b (principalPairs r ∘ x) (smoothModulus r d)) ↔
      ∀ w, (collect π fun k => b k w / (finiteProduct (x k) : ℂ)) =
        (collect π fun k => c k w) := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  have hg := (finite_genuine_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ sampleUnit r) (principalPairs r ∘ x) (sampleUnit_project r) hb).mp h
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one] at hg
  have hK (i : I) : factors μ dt (realLambda ∘ a) t i ≠ 0 :=
    real_factor_ne_zero (μ i) (dt i) (t i) (a i)
  rw [principal_auxiliary_iff r hr hW hz A hinj μ dt π x hx a t ν hu hν χ θ s hχ hθ Q p b]
  refine forall_congr' fun w => ?_
  rw [hg w, (weights_injective hz A hK).eq_iff, eq_comm]

include hr hW hinj hx hu hν hχ hθ h in
theorem principal_unique_iff (hπ : Function.Injective π) (b : H → LocalRow d W →₀ ℂ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ sampleUnit r)
      (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p b (principalPairs r ∘ x) (smoothModulus r d)) ↔
      b = principalMass c x := by
  rw [principal_compensation_iff r hr hW hz A hinj μ dt π x hx a t ν hu hν χ θ s hχ hθ Q p c h b]
  have hs (v : H → ℂ) (k : H) : collect π v (π k) = v k := by
    unfold collect
    exact Finset.sum_eq_single_of_mem k (by simp) fun l hl hne =>
      False.elim (hne (hπ (Finset.mem_filter.mp hl).2))
  constructor
  · intro he
    funext k
    apply Finsupp.ext
    intro w
    have hw := congrFun (he w) (π k)
    rw [hs, hs, div_eq_iff (Units.ne_zero _)] at hw
    rw [hw, principalMass, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · rintro rfl w
    congr 1
    funext k
    rw [principalMass, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (Units.ne_zero _)]

include hr hW hinj hx hu hν hχ hθ in
/-- If the auxiliary coefficients stay fixed under independent variations of the lifts,
even allowing a fresh rescaling of the regular rows each time, both families must vanish. -/
theorem fixed_principal_iff :
    (∀ y ∈ principalFibre T x, ∃ R : Row d W → ℂˣ,
      Interpolates (auxiliaryRows r (scaledSample R) a t ν (principalPairs r ∘ sampleUnit r)
        (smoothModulus r d) χ θ s)
        (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ y) (smoothModulus r d))) ↔
      p = 0 ∧ c = 0 := by
  have hy (y : H → (Extension d)ˣ) (hmem : y ∈ principalFibre T x) (k : H) :
      atReal r (hilbertMap d (y k)) = z (π k) := by rw [(hmem k).1, hx]
  constructor
  · intro hall
    have hp (y) (hmem : y ∈ principalFibre T x) (w : LocalRow d W) :
        (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
          (collect π fun k => c k w / (finiteProduct (y k) : ℂ)) := by
      obtain ⟨R, hR⟩ := hall y hmem
      exact (principal_auxiliary_iff r hr hW hz A hinj μ dt π y (hy y hmem) a t ν hu hν
        χ θ s hχ hθ R p c).mp hR w
    have hK (i : I) : factors μ dt (realLambda ∘ a) t i ≠ 0 :=
      real_factor_ne_zero (μ i) (dt i) (t i) (a i)
    have hc : c = 0 := by
      funext k
      apply Finsupp.ext
      intro w
      exact collect_constant_zero T π x (fun l => c l w) (fun y hmem =>
        weights_injective hz A hK ((hp y hmem w).symm.trans (hp x (mem_principalFibre T x) w))) k
    refine ⟨?_, hc⟩
    funext j e
    apply Finsupp.ext
    intro w
    simpa [hc, weights, collect] using congrFun (congrFun (hp x (mem_principalFibre T x) w) j) e
  · rintro ⟨rfl, rfl⟩ y hmem
    refine ⟨1, (principal_auxiliary_iff r hr hW hz A hinj μ dt π y (hy y hmem) a t ν hu hν
      χ θ s hχ hθ 1 0 0).mpr ?_⟩
    intro w
    funext j e
    simp [weights, collect]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
