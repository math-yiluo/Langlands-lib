import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Presenting the complex field by reduction at large primes -/

noncomputable section

namespace Langlands

open Cardinal Filter Polynomial Function

variable {ι : Type} (U : Ultrafilter ι) (K : ι → Type) [∀ i, Field (K i)]

/-- The kernel of the map from the product of fields to their ultraproduct. -/
def ultraZeroIdeal : Ideal (∀ i, K i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i hi => by simp [hi.1, hi.2]
  smul_mem' := by
    intro c x hx
    exact Eventually.mono hx fun i hi => by simp [smul_eq_mul, hi]

instance ultraZeroIdeal_isMaximal : (ultraZeroIdeal U K).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · obtain ⟨i, hi⟩ := (show ∀ᶠ i in U, (1 : K i) = 0 from h).exists
    exact one_ne_zero hi
  · have hn : ∀ᶠ i in U, x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have h : 1 - (fun i => (x i)⁻¹) * x ∈ ultraZeroIdeal U K :=
      hn.mono fun i hi => by simp [hi]
    simpa using J.add_mem (hJ h) (J.mul_mem_left (fun i => (x i)⁻¹) hxJ)

variable [∀ i, IsAlgClosed (K i)]

private theorem closed_of_ultra {Q : Type} [Field Q] (q : (∀ i, K i) →+* Q)
    (hq : Surjective q) (hz : ∀ x, q x = 0 ↔ ∀ᶠ i in U, x i = 0) : IsAlgClosed Q := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  obtain ⟨f, hf⟩ := Polynomial.map_surjective q hq p
  have hn : ∀ᶠ i in U, f.coeff p.natDegree i ≠ 0 := by
    rw [Ultrafilter.eventually_not, ← hz, ← coeff_map, hf, coeff_natDegree, hp.leadingCoeff]
    exact one_ne_zero
  let e := Pi.evalRingHom K
  have he (i : ι) (h : f.coeff p.natDegree i ≠ 0) : ∃ a : K i, (f.map (e i)).eval a = 0 := by
    have hc : (f.map (e i)).coeff p.natDegree ≠ 0 := by rw [coeff_map]; exact h
    apply IsAlgClosed.exists_root
    exact ((show (0 : WithBot ℕ) < p.natDegree by exact_mod_cast hi.natDegree_pos).trans_le
      (le_degree_of_ne_zero hc)).ne'
  choose! x hx using he
  refine ⟨q x, ?_⟩
  rw [← hf, eval_map, eval₂_at_apply, hz]
  filter_upwards [hn] with i hi'
  have he' := hx i hi'
  change (f.map (e i)).eval (e i x) = 0 at he'
  rw [eval_map, eval₂_at_apply] at he'
  exact he'

variable (F : ℕ → Type) [∀ i, Field (F i)]

private theorem cardinal_ultra (u : Ultrafilter ℕ) (hF : ∀ i, #(F i) = 𝔠) :
    #((∀ i, F i) ⧸ ultraZeroIdeal u F) = 𝔠 := by
  classical
  let e (i : ℕ) := (Cardinal.eq.mp ((hF i).trans mk_complex.symm)).some
  let q := Ideal.Quotient.mk (ultraZeroIdeal u F)
  apply le_antisymm
  · have hin : Injective (fun x : ∀ i, F i => fun i => e i (x i)) :=
      fun x y h => funext fun i => (e i).injective (congrFun h i)
    refine (mk_le_of_surjective (show Surjective q from Ideal.Quotient.mk_surjective)).trans
      ((mk_le_of_injective hin).trans ?_)
    rw [mk_arrow, mk_complex, mk_nat, lift_id, lift_id, continuum_power_aleph0]
  · rw [← mk_complex]
    apply mk_le_of_injective (f := fun z : ℂ => q fun i => (e i).symm z)
    intro x y he
    have he' : (∀ᶠ i in u, (e i).symm x - (e i).symm y = 0) := Ideal.Quotient.eq.mp he
    obtain ⟨i, hi⟩ := he'.exists
    exact (e i).symm.injective (sub_eq_zero.mp hi)

/-- The limit along a nonprincipal ultrafilter of algebraically closed fields of
continuum cardinality and growing positive characteristic is isomorphic to `ℂ`. -/
theorem exists_complex_ultra [∀ i, IsAlgClosed (F i)]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (p : ℕ → ℕ) [∀ i, CharP (F i) (p i)] (hp : ∀ i, i < p i)
    (hF : ∀ i, #(F i) = 𝔠) : ∃ q : (∀ i, F i) →+* ℂ, Surjective q ∧
      ∀ x, q x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  let I := ultraZeroIdeal u F
  let Q := (∀ i, F i) ⧸ I
  let : Field Q := Ideal.Quotient.field I
  let q : (∀ i, F i) →+* Q := Ideal.Quotient.mk I
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have hz : ∀ x, q x = 0 ↔ ∀ᶠ i in u, x i = 0 := fun _ => Ideal.Quotient.eq_zero_iff_mem
  have : IsAlgClosed Q := closed_of_ultra u F q hq hz
  have : CharZero Q := by
    apply charZero_of_inj_zero
    intro n hn
    rw [← map_natCast q, hz] at hn
    obtain ⟨i, hi, hi'⟩ := (hn.and ((eventually_ge_atTop n).filter_mono hu)).exists
    by_contra hne
    have hd := (CharP.cast_eq_zero_iff (F i) (p i) n).mp (by simpa using hi)
    exact (hi'.trans_lt (hp i)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  have hc : #Q = 𝔠 := cardinal_ultra F u hF
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (show ℵ₀ < #Q by
    rw [hc]; exact aleph0_lt_continuum) (Cardinal.eq.mp (hc.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp q, e.surjective.comp hq, fun x =>
    (show e (q x) = 0 ↔ q x = 0 from map_eq_zero_iff e e.injective).trans (hz x)⟩

/-- An algebraically closed coefficient field of the cardinality of `ℂ` in
prime characteristic `p`. -/
abbrev LargePrimeField (p : ℕ) [Fact p.Prime] :=
  AlgebraicClosure (FractionRing (MvPolynomial ℂ (ZMod p)))

variable (p : ℕ) [Fact p.Prime]


theorem mk_largePrimeField : #(LargePrimeField p) = 𝔠 := by
  let R := FractionRing (MvPolynomial ℂ (ZMod p))
  have hr : #R = 𝔠 := by
    change #(FractionRing (MvPolynomial ℂ (ZMod p))) = _
    rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max, mk_complex,
      max_eq_right (mk_le_aleph0.trans aleph0_lt_continuum.le), max_eq_left aleph0_lt_continuum.le]
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max R (LargePrimeField p)).trans ?_) ?_
  · rw [hr, max_eq_left aleph0_lt_continuum.le]
  · rw [← hr]
    exact mk_le_of_injective (algebraMap R (LargePrimeField p)).injective

theorem uncountable_largePrimeField : Uncountable (LargePrimeField p) := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_largePrimeField]
  exact aleph0_lt_continuum

end Langlands
