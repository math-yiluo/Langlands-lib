import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Valuative bounds on powers over a curve field -/

noncomputable section
universe u
open Algebra Polynomial
open scoped nonZeroDivisors
namespace Langlands.Endoscopy.Weighted.CurvePowerBounds

variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L]

/-- Each valuation ring containing the constants admits a single denominator for all powers. -/
def BoundedPowers (x : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ V) →
    ∃ d : L, d ≠ 0 ∧ ∀ n : ℕ, d * x ^ n ∈ V

variable {k}
private lemma adjoin_mem {A : Type u} [CommRing A] [Algebra A L] (V : ValuationSubring L)
    (hA : ∀ a : A, algebraMap A L a ∈ V) {x : L} (hx : x ∈ V) {y : L} (hy : y ∈ A[x]) :
    y ∈ V := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact (Set.mem_singleton_iff.mp hz).symm ▸ hx
  | algebraMap a => exact hA a
  | add _ _ _ _ h g => exact add_mem h g
  | mul _ _ _ _ h g => exact mul_mem h g

/-- No nonzero polynomial in the inverse can clear denominators of all powers
when the element is outside the valuation ring. -/
private lemma polynomial_bound (V : ValuationSubring L) (hk : ∀ a : k, algebraMap k L a ∈ V)
    {x : L} (hx : x ∉ V) (p : k[X]) (hp : p ≠ 0)
    (hb : ∀ n : ℕ, aeval x⁻¹ p * x ^ n ∈ V) : False := by
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ V.zero_mem)
  have hv := (V.mem_or_inv_mem x).resolve_left hx
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [C_0, sub_zero, X_dvd_iff] at e hq
  have hq' : x * aeval x⁻¹ q ∈ V := by
    have h := hb (p.rootMultiplicity 0 + 1)
    set n := p.rootMultiplicity 0
    rw [e, map_mul, aeval_X_pow, inv_pow, pow_succ,
      ← mul_assoc, mul_right_comm _ (aeval _ _) (x ^ n),
      inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul, mul_comm] at h
    exact h
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
  have he := congrArg (aeval x⁻¹) hr
  rw [map_sub, aeval_C, map_mul, aeval_X] at he
  have hr' : aeval x⁻¹ r ∈ V := adjoin_mem V hk hv (aeval_mem_adjoin_singleton k _)
  have h : x * algebraMap k L (q.coeff 0) ∈ V := by
    rw [← sub_sub_cancel (aeval x⁻¹ q) (algebraMap k L (q.coeff 0)), he, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    exact sub_mem hq' hr'
  apply hx
  have h' := mul_mem h (hk (q.coeff 0)⁻¹)
  rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, mul_one] at h'

/-- The denominator may be arbitrary. Algebraicity over the inverse coordinate
allows us to replace it by a polynomial in that coordinate. -/
theorem BoundedPowers.integral {x : L} (hb : BoundedPowers k x)
    (hd : trdeg k L ≤ 1) : IsIntegral k x := by
  by_contra hi
  have hn : x ∉ (integralClosure k L).toSubring := hi
  obtain ⟨V,hV,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  have hk : ∀ a : k, algebraMap k L a ∈ V := fun a => hV ((integralClosure k L).algebraMap_mem a)
  obtain ⟨d, hd0, h⟩ := hb V hk
  have ht : Transcendental k x⁻¹ := fun h => hi (IsAlgebraic.inv_iff.mp h).isIntegral
  have hi' : AlgebraicIndependent k (fun _ : PUnit.{u+1} => x⁻¹) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have ha := (hi'.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hd)).isAlgebraic
  rw [Set.range_const] at ha
  obtain ⟨t, ht', r, hr, he⟩ := (ha.isAlgebraic d).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero hd0)
  have hA : ∀ r : k[x⁻¹], algebraMap k[x⁻¹] L r ∈ V :=
    fun r => adjoin_mem V hk ((V.mem_or_inv_mem x).resolve_left hx) r.property
  have htV := adjoin_mem V hA (show d ∈ V by simpa using h 0) ht'
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval k x⁻¹ r
  apply polynomial_bound V hk hx p
  · intro hp0
    apply hr
    exact Subtype.ext (hp.symm.trans (by rw [hp0, map_zero]; rfl))
  · intro n
    rw [hp, show (r : L) = d * t from he.symm, mul_right_comm]
    exact mul_mem (h n) htV

/-- Over a finite constant field a nonzero value with bounded powers is torsion. -/
theorem BoundedPowers.finiteOrder [Finite k] {x : Lˣ} (hb : BoundedPowers k (x : L))
    (hd : trdeg k L ≤ 1) : IsOfFinOrder x := by
  let E := IntermediateField.adjoin k ({(x : L)} : Set L)
  have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional (hb.integral hd)
  have : Finite E := Module.finite_of_finite k
  let a : E := ⟨x, IntermediateField.subset_adjoin _ _ rfl⟩
  have ha : a ≠ 0 := fun e => x.ne_zero (congrArg Subtype.val e)
  apply Units.isOfFinOrder_val.mp
  exact E.val.toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.mpr
    (isOfFinOrder_of_finite (Units.mk0 a ha)))

/-- It suffices to bound powers on a finite system of separating characters. -/
theorem finiteOrder_of_characters [Finite k] {G ι : Type*} [Group G] [Finite ι]
    (χ : G →* (ι → Lˣ)) (hχ : Function.Injective χ) {g : G}
    (hb : ∀ i, BoundedPowers k (χ g i : L)) (hd : trdeg k L ≤ 1) : IsOfFinOrder g := by
  apply hχ.isOfFinOrder_iff.mp
  exact IsOfFinOrder.pi fun i => (hb i).finiteOrder hd

/-- The killing exponent may be chosen invertible over the constant field. -/
theorem exists_exponent [Finite k] {G ι : Type*} [Group G] [Finite ι]
    (χ : G →* (ι → Lˣ)) (hχ : Function.Injective χ) {g : G}
    (hb : ∀ i, BoundedPowers k (χ g i : L)) (hd : trdeg k L ≤ 1) :
    ∃ m : ℕ, IsUnit (m : k) ∧ g ^ m = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let n (i : ι) := orderOf (χ g i : L)
  refine ⟨∏ i, n i, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · rw [Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have : NeZero (n i) := ⟨(Units.isOfFinOrder_val.mpr ((hb i).finiteOrder hd)).orderOf_pos.ne'⟩
    have h : NeZero (n i : L) := (IsPrimitiveRoot.orderOf (χ g i : L)).neZero'
    intro e
    apply h.out
    simpa using congrArg (algebraMap k L) e
  · apply hχ
    rw [map_pow, map_one]
    funext i
    change (χ g i) ^ (∏ i, n i) = 1
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← orderOf_units]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)

end Langlands.Endoscopy.Weighted.CurvePowerBounds
