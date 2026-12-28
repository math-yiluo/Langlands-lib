import Langlands.Endoscopy.EllipticSL2.RealProductPrincipal

/-! # Truncation of the finite comparison on principal lifts -/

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

def truncatedProduct (x : (Extension d)ˣ) : ℂˣ := ∏ v ∈ T, finiteModulus x v

def omittedProduct (x : (Extension d)ˣ) : ℂˣ :=
  ∏ᶠ v ∈ (T : Set (FinitePlace K))ᶜ, finiteModulus x v

theorem truncated_mul_omitted (x : (Extension d)ˣ) :
    truncatedProduct T x * omittedProduct T x = finiteProduct x := by
  have h := finprod_mem_union' (f := finiteModulus x)
    (disjoint_compl_right (a := (T : Set (FinitePlace K))))
    ((finiteModulus_support x).subset Set.inter_subset_right)
    ((finiteModulus_support x).subset Set.inter_subset_right)
  rw [Set.union_compl_self, finprod_mem_univ, finprod_mem_coe_finset] at h
  exact h.symm

theorem truncated_eq_iff (x : (Extension d)ˣ) :
    truncatedProduct T x = finiteProduct x ↔ omittedProduct T x = 1 := by
  rw [← truncated_mul_omitted T x, eq_comm, mul_eq_left]

/-- Every enlargement of one finite set works simultaneously for the prescribed lifts. -/
theorem exists_truncation [Finite H] (x : H → (Extension d)ˣ) :
    ∃ U : Finset (FinitePlace K), ∀ T : Finset (FinitePlace K), U ⊆ T →
      ∀ k, truncatedProduct T (x k) = finiteProduct (x k) := by
  classical
  have hf := Set.finite_iUnion fun k => finiteModulus_support (x k)
  refine ⟨hf.toFinset, fun T hT k => ?_⟩
  exact (finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
    hT (hf.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨k, hv⟩))).symm

variable (r : I ↪ RealPlace K) [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (hr : Function.Surjective (fun i => (r i).val))

include hr in
theorem truncated_character (x : (Extension d)ˣ) :
    truncatedProduct T x * character (fun i => modulus (radicands r d i)) (principalPairs r x) =
      (omittedProduct T x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_right_comm, truncated_mul_omitted]
  exact principal_product r hr x

variable {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

def truncatedMass (c : H → LocalRow d W →₀ ℂ) (x : H → (Extension d)ˣ) (k : H) :=
  twistMass (fun _ => truncatedProduct T (x k)) (c k)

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

include hr hW hinj hx hu hν hχ hθ h in
theorem truncated_cancellation_iff :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ sampleUnit r)
      (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p (truncatedMass T c x) (principalPairs r ∘ x)
        (smoothModulus r d)) ↔
      ∀ w j, ∑ k with π k = j, c k w * (((omittedProduct T (x k))⁻¹ : ℂˣ) - (1 : ℂ)) = 0 := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  unfold truncatedMass
  rw [finite_cancellation_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ sampleUnit r) (principalPairs r ∘ x) (sampleUnit_project r) hb
    (smoothModulus r d) χ θ s hχ hθ Q h (fun k _ => truncatedProduct T (x k))]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one,
    ← Units.val_mul, truncated_character T r hr]

include hr hW hinj hx hu hν hχ hθ in
theorem truncated_all_iff [Nonempty (LocalRow d W)] :
    (∀ (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ sampleUnit r))
        (finiteGenuineValues r hz A p c (principalPairs r ∘ x)) →
      Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ sampleUnit r)
        (smoothModulus r d) χ θ s)
        (finiteAuxiliaryValues r hz A p (truncatedMass T c x) (principalPairs r ∘ x)
          (smoothModulus r d))) ↔
      ∀ k, omittedProduct T (x k) = 1 := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  unfold truncatedMass
  rw [finite_all_iff r hW hz A hinj μ dt t π a ν hu hν
    (principalPairs r ∘ sampleUnit r) (principalPairs r ∘ x) (sampleUnit_project r) hb
    (smoothModulus r d) χ θ s hχ hθ Q (fun k _ => truncatedProduct T (x k))]
  simp only [Function.comp_apply, truncated_character T r hr, inv_eq_one, forall_const]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
