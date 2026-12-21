import Langlands.Endoscopy.Global.JointOrbital

/-! # Matching on the joint archimedean test space -/

noncomputable section

open scoped Classical
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Global.InfiniteData

variable {F : Type} [Field F] [NumberField F] {A B : InfiniteData F}
  (L : ∀ w, LocalLocus (A w) (B w))

/-- Index by all tuples of strongly regular rows, including rows with no image. -/
def regular : Set B.Index := {q | ∀ w, q w ∈ (L w).regular}

variable {L} (d : ∀ w, (L w).Factors) {a : ∀ w, (A w).OrbitalInputs}
  (h : Integrals a) (b : ∀ w, (B w).StableInputs)
  (k : Integrals (fun w => (b w).toOrbitalInputs)) (R : ∀ w q, (L w).Classes q)

def localRow (q : regular L) (w : NumberField.InfinitePlace F) : (L w).regular :=
  ⟨q.val w, q.property w⟩

/-- Rational class representatives in a product row. -/
def sources (q : regular L) : Finset A.Index :=
  Fintype.piFinset fun w => (R w (localRow q w)).reps

/-- Product of factors in normalized orbital coordinates. -/
def factor (q : regular L) (p : A.Index) : ℂ := ∏ w, (d w).Δ (localRow q w) (p w)

theorem factor_ne_zero (q : regular L) (p : A.Index) :
    factor d q p ≠ 0 ↔ ∀ w, (L w).image (q.val w) (p w) := by
  simp only [factor, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const,
    LocalLocus.Factors.support, localRow]

/-- The joint matching matrix acts on the actual product orbital integrals. -/
def matching (h : Integrals a) (b : ∀ w, (B w).StableInputs)
    (k : Integrals (fun w => (b w).toOrbitalInputs)) (R : ∀ w q, (L w).Classes q) :
    Matching h.tests (stableTests b k) where
  regular := regular L
  coeff q := ∑ p ∈ sources R q, Finsupp.single p (factor d q p)

theorem row_eq_sum (q : regular L) :
    (matching d h b k R).row q = ∑ p ∈ sources R q, factor d q p • h.orbital p := by
  change Finsupp.linearCombination ℂ h.orbital
    (∑ p ∈ sources R q, Finsupp.single p (factor d q p)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => Finsupp.linearCombination_single _ _ _

theorem row_pure (q : regular L) (f : ∀ w, (A w).Test) :
    (matching d h b k R).row q (A.pure f) =
      ∏ w, (LocalLocus.matching (d w) (a w) (b w) (R w)).row (localRow q w) (f w) := by
  rw [row_eq_sum]
  change (∑ p ∈ sources R q, factor d q p • h.orbital p) (A.pure f) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h.orbital_pure,
    factor, ← Finset.prod_mul_distrib, LocalLocus.row_eq_sum, LocalLocus.sum]
  refine (Finset.prod_univ_sum (fun w => (R w (localRow q w)).reps)
    (fun w p => (d w).Δ (localRow q w) p * (a w).orbital p (f w))).symm.trans ?_
  refine Finset.prod_congr rfl fun w _ => ?_
  change _ = (∑ p ∈ (R w (localRow q w)).reps, (d w).Δ (localRow q w) p •
    (a w).orbital p) (f w)
  rw [LinearMap.sum_apply]
  rfl

/-- The local equations suffice for a product of local tests. -/
theorem matches_pure {f : ∀ w, (A w).Test} {g : ∀ w, (B w).Test}
    (e : ∀ w (q : (L w).regular), (b w).orbital q.val (g w) =
      (LocalLocus.matching (d w) (a w) (b w) (R w)).row q (f w)) (q : regular L) :
    stable b k q.val (B.pure g) = (matching d h b k R).row q (A.pure f) := by
  rw [stable_pure, row_pure]
  exact Finset.prod_congr rfl fun w _ => e w (localRow q w)

/-- Classical matching involves exactly the product of the full factors. -/
def ClassicalMatch (h : Integrals a) (b : ∀ w, (B w).StableInputs)
    (k : Integrals (fun w => (b w).toOrbitalInputs)) (R : ∀ w q, (L w).Classes q)
    (f : A.Test) (g : B.Test) : Prop :=
  ∀ q : regular L, stableClassical b k q.val g = ∑ p ∈ sources R q,
    (∏ w, (d w).full (localRow q w) (p w)) * h.classical p f

theorem full_eq (q : regular L) (p : A.Index) :
    (∏ w, (d w).full (localRow q w) (p w)) = factor d q p * weight p / weight q.val := by
  simp only [LocalLocus.Factors.full, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rfl

theorem row_classical (q : regular L) (f : A.Test) :
    (matching d h b k R).row q f = weight q.val * ∑ p ∈ sources R q,
      (∏ w, (d w).full (localRow q w) (p w)) * h.classical p f := by
  rw [row_eq_sum]
  change (∑ p ∈ sources R q, factor d q p • h.orbital p) f = _
  rw [LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Integrals.orbital, LinearMap.smul_apply, smul_eq_mul,
    full_eq, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (weight_ne_zero q.val)]

theorem classicalMatch_iff (f : A.Test) (g : B.Test) :
    ClassicalMatch d h b k R f g ↔ ∀ q : regular L,
      stable b k q.val g = (matching d h b k R).row q f := by
  apply forall_congr'
  intro q
  rw [row_classical]
  change _ ↔ weight q.val * stableClassical b k q.val g = _
  exact (mul_right_inj' (weight_ne_zero q.val)).symm

end Langlands.Endoscopy.Global.InfiniteData
