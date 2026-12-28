import Langlands.Endoscopy.EllipticSL2.RealProductHeckeVariation

/-! # Finite choices of auxiliary coefficients under independent changes of lifts -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  (ψ : HeckeCharacter K) (T : Finset (FinitePlace K))
  [Fintype I] [Fintype H] [DecidableEq J] (π : H → J)

/-- Coefficients after division by the complementary product and collection
over each central point. -/
def heckeTotals (x : H → (Extension d)ˣ) (c : H → LocalRow d W →₀ ℂ) (w : LocalRow d W) :=
  collect π fun k => c k w / (heckeComplement ψ r (x k) : ℂ)

theorem heckeTotals_mass (x : H → (Extension d)ˣ) (c : H → LocalRow d W →₀ ℂ) (w : LocalRow d W) :
    heckeTotals r ψ π x (heckeMass r ψ c x) w = collect π (fun k => c k w) := by
  unfold heckeTotals
  congr 1
  funext k
  rw [heckeMass, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (Units.ne_zero _)]

section Variation
variable [DecidableEq H]

private theorem totals_update (y : H → (Extension d)ˣ) (k : H) (a b : (Extension d)ˣ)
    (c : H → LocalRow d W →₀ ℂ)
    (he : heckeTotals r ψ π (Function.update y k a) c =
      heckeTotals r ψ π (Function.update y k b) c)
    (hc : c k ≠ 0) : heckeComplement ψ r a = heckeComplement ψ r b := by
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hc
  have h := congrFun (congrFun he w) (π k)
  unfold heckeTotals collect at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (by simp) (fun l _ hl => by simp [hl]),
    sub_eq_zero, Function.update_self, Function.update_self,
    div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)] at h
  exact Units.ext (mul_left_cancel₀ hw h.symm)

private theorem totals_update_zero (y : H → (Extension d)ˣ) (k : H) (a : (Extension d)ˣ)
    (c : H → LocalRow d W →₀ ℂ) (hc : c k = 0) :
    heckeTotals r ψ π (Function.update y k a) c = heckeTotals r ψ π y c := by
  funext w
  unfold heckeTotals
  congr 1
  funext l
  by_cases hl : l = k
  · simp [hl, hc]
  · rw [Function.update_of_ne hl]

end Variation

variable [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (x : H → (Extension d)ˣ) {B : Set (H → LocalRow d W →₀ ℂ)} (hB : B.Finite)

include hB in
/-- If the selected pullbacks are nontrivial as a family, a finite set of possible
coefficient families can maintain a prescribed total for all lifts only at zero. -/
theorem heckeTotals_finite_iff (hρ : ¬ ∀ i, heckeReal ψ r d i = 1)
    (m : LocalRow d W → J → ℂ) :
    (∀ y : H → (Extension d)ˣ, (∀ k, y k ∈ heckeFibre ψ T (x k)) →
      ∃ c ∈ B, heckeTotals r ψ π y c = m) ↔ 0 ∈ B ∧ m = 0 := by
  classical
  constructor
  · intro h
    have aux (s : Finset H) (y : H → (Extension d)ˣ) (hy : ∀ k, y k ∈ heckeFibre ψ T (x k)) :
        ∃ c ∈ B, heckeTotals r ψ π y c = m ∧ ∀ k ∈ s, c k = 0 := by
      induction s using Finset.induction_on generalizing y with
      | empty =>
        obtain ⟨c, hc, he⟩ := h y hy
        exact ⟨c, hc, he, by simp⟩
      | @insert k s _ ih =>
        let D (c : H → LocalRow d W →₀ ℂ) : Set ℂˣ :=
          {z | c k ≠ 0 ∧ ∃ a, heckeTotals r ψ π (Function.update y k a) c = m ∧
            heckeComplement ψ r a = z}
        have hD : (⋃ c ∈ B, D c).Finite := by
          refine hB.biUnion fun c _ => Set.Subsingleton.finite ?_
          rintro _ ⟨hc, a, ha, rfl⟩ _ ⟨_, b, hb, rfl⟩
          exact totals_update r ψ π y k a b c (ha.trans hb.symm) hc
        obtain ⟨a, ha, hn⟩ := exists_heckeFibre_avoid ψ T r (x k) hρ hD
        have hy' (l : H) : Function.update y k a l ∈ heckeFibre ψ T (x l) := by
          by_cases hl : l = k
          · simpa [hl] using ha
          · rw [Function.update_of_ne hl]
            exact hy l
        obtain ⟨c, hc, he, hs⟩ := ih _ hy'
        have hk : c k = 0 := by
          by_contra hne
          exact hn (Set.mem_biUnion hc (show heckeComplement ψ r a ∈ D c from ⟨hne, a, he, rfl⟩))
        rw [totals_update_zero r ψ π y k a c hk] at he
        refine ⟨c, hc, he, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hk
        · exact hs l hl
    obtain ⟨c, hc, he, hs⟩ := aux Finset.univ x (fun k => mem_heckeFibre ψ T (x k))
    have hc0 : c = 0 := funext fun k => hs k (Finset.mem_univ _)
    subst c
    refine ⟨hc, he.symm.trans ?_⟩
    funext w j
    simp [heckeTotals, collect]
  · rintro ⟨hb, rfl⟩ y _
    refine ⟨0, hb, ?_⟩
    funext w j
    simp [heckeTotals, collect]

omit [Nonempty I] in
theorem hecke_character (y : (Extension d)ˣ) :
    character (heckeReal ψ r d) (principalPairs r y) = (heckeComplement ψ r y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hecke_product ψ r y)

variable [DecidableEq I] [Fintype J] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))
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
theorem hecke_auxiliary_iff (Q : Row d W → ℂˣ) (c : H → LocalRow d W →₀ ℂ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
      (smoothHeckeReal ψ r d) χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x) (smoothHeckeReal ψ r d)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (heckeTotals r ψ π x c w) := by
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  have hσ (v : globalSamples r S d W) :
      project (genuine _) (roots ((principalPairs r ∘ X) v)) = v.val :=
    (principalPairs_project r (X v)).trans (hX v)
  rw [finite_auxiliary_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ X) (principalPairs r ∘ x) hσ hb (smoothHeckeReal ψ r d) χ θ s hχ hθ Q]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one,
    hecke_character r ψ, Units.val_inv_eq_inv_val, heckeTotals, div_eq_mul_inv]

include hW hinj hx hu hν hχ hθ hX in
theorem trivial_hecke_choices_iff (hρ : ∀ i, heckeReal ψ r d i = 1) :
    (∀ y : H → (Extension d)ˣ, (∀ k, y k ∈ heckeFibre ψ T (x k)) →
      ∃ c ∈ B, ∃ Q : Row d W → ℂˣ,
        Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
          (smoothHeckeReal ψ r d) χ θ s)
          (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ y) (smoothHeckeReal ψ r d))) ↔
      ∃ c ∈ B, ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w) := by
  constructor
  · intro hall
    obtain ⟨c, hc, Q, hQ⟩ := hall x (fun k => mem_heckeFibre ψ T (x k))
    rw [hecke_auxiliary_iff r ψ π x hW hz A hinj μ dt hx a t ν hu hν χ θ s hχ hθ X hX] at hQ
    exact ⟨c, hc, by simpa only [heckeTotals, heckeComplement_trivial r ψ hρ,
      Units.val_one, div_one] using hQ⟩
  · rintro ⟨c, hc, he⟩ y hm
    have hy (k : H) : atReal r (hilbertMap d (y k)) = z (π k) := by rw [(hm k).1, hx]
    refine ⟨c, hc, 1, (hecke_auxiliary_iff r ψ π y hW hz A hinj μ dt hy a t ν hu hν
      χ θ s hχ hθ X hX p 1 c).mpr ?_⟩
    simpa only [heckeTotals, heckeComplement_trivial r ψ hρ, Units.val_one, div_one] using he

variable [∀ i, (dt i).IsHaarMeasure]

include hB hW hinj hx hu hν hχ hθ hX in
theorem finite_hecke_choices_iff (hρ : ¬ ∀ i, heckeReal ψ r d i = 1) :
    (∀ y : H → (Extension d)ˣ, (∀ k, y k ∈ heckeFibre ψ T (x k)) →
      ∃ c ∈ B, ∃ Q : Row d W → ℂˣ,
        Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
          (smoothHeckeReal ψ r d) χ θ s)
          (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ y) (smoothHeckeReal ψ r d))) ↔
      0 ∈ B ∧ p = 0 := by
  have hy (y : H → (Extension d)ˣ) (hm : ∀ k, y k ∈ heckeFibre ψ T (x k)) (k : H) :
      atReal r (hilbertMap d (y k)) = z (π k) := by rw [(hm k).1, hx]
  constructor
  · intro hall
    have hp (y) (hm : ∀ k, y k ∈ heckeFibre ψ T (x k)) :
        ∃ c ∈ B, ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
          (heckeTotals r ψ π y c w) := by
      obtain ⟨c, hc, Q, hQ⟩ := hall y hm
      exact ⟨c, hc, (hecke_auxiliary_iff r ψ π y hW hz A hinj μ dt (hy y hm) a t ν hu hν
        χ θ s hχ hθ X hX p Q c).mp hQ⟩
    obtain ⟨c₀, _, h₀⟩ := hp x (fun k => mem_heckeFibre ψ T (x k))
    have hK (i : I) : factors μ dt (realLambda ∘ a) t i ≠ 0 :=
      real_factor_ne_zero (μ i) (dt i) (t i) (a i)
    have he := (heckeTotals_finite_iff r ψ T π x hB hρ (heckeTotals r ψ π x c₀)).mp
      fun y hm => by
        obtain ⟨c, hc, h⟩ := hp y hm
        exact ⟨c, hc, funext fun w => weights_injective hz A hK ((h w).symm.trans (h₀ w))⟩
    refine ⟨he.1, ?_⟩
    funext j e
    apply Finsupp.ext
    intro w
    simpa [he.2, weights] using congrFun (congrFun (h₀ w) j) e
  · rintro ⟨hb, rfl⟩ y hm
    refine ⟨0, hb, 1, (hecke_auxiliary_iff r ψ π y hW hz A hinj μ dt (hy y hm) a t ν hu hν
      χ θ s hχ hθ X hX 0 1 0).mpr ?_⟩
    intro w
    funext j e
    simp [weights, heckeTotals, collect]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
