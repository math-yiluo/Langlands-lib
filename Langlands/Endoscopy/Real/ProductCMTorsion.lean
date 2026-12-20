import Langlands.Endoscopy.Real.ProductCMRamification
import Langlands.Global.Arithmetic.HenniartCompletionConjugation
import Langlands.Global.CompletionPadicTower

/-! # Two ramified primes and the roots of unity of a CM field -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.CompletionPadic Global.AdelicFunctoriality Global.CMHalfWeight
  ClassFieldTheory.Global IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField (IsCMField IsTotallyReal)
open NumberField.Units (torsion torsionOrder)

universe u v
variable {E : Type v} [Field E] [NumberField E] [IsCMField E]

namespace Axis

variable (B : Axis E)

theorem anti_mem (a : 𝓞 E) (ha : IsCMField.complexConj E a = -(a : E)) : a ∈ B.w.asIdeal := by
  by_contra h
  have hn : (a : E) ≠ 0 := by
    intro hz
    exact h ((NumberField.RingOfIntegers.coe_injective (show (a : E) = ((0 : 𝓞 E) : E) from hz)) ▸
      B.w.asIdeal.zero_mem)
  let x := Units.mk0 (a : E) hn
  have hr : conjugationRatio x = -1 := by
    rw [conjugationRatio, div_eq_iff_eq_mul]
    apply Units.ext
    change (a : E) = (-1 : E) * IsCMField.complexConj E a
    rw [ha, neg_one_mul, neg_neg]
  have he : ideleConjugationRatio (diagonalUnits E (x / B.b)) = 1 := by
    rw [map_div, map_div, ideleConjugationRatio_diagonal, ideleConjugationRatio_diagonal,
      B.anti, hr, div_self']
  let f := (topologicalData B.w).orderHom.comp
    ((finiteIdeleProjection E B.w).toMonoidHom.comp (diagonalUnits E))
  have hz : (f x).toAdd = 0 := by
    change (topologicalData B.w).ord (algebraMap E (FiniteCompletion E B.w) (a : E)) = 0
    unfold PadicField.TopologicalData.ord
    simp only [FiniteExtension.topologicalData_discreteValuation, algebraMap_adicCompletion,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, valuedAdicCompletion_eq_valuation']
    change -WithZero.log (B.w.valuation E (algebraMap (𝓞 E) E a)) = 0
    rw [valuation_of_algebraMap, (B.w.intValuation_eq_one_iff_mem_primeCompl a).mpr h]
    simp
  have h₁ : Even (f (x / B.b)).toAdd := B.even _ he
  rw [map_div] at h₁
  change Even ((f x).toAdd - (f B.b).toAdd) at h₁
  rw [hz, zero_sub, even_neg] at h₁
  exact Int.not_even_iff_odd.mpr B.odd h₁

theorem square_mod (ζ : torsion E) :
    Ideal.Quotient.mk B.w.asIdeal ((ζ.val : 𝓞 E) ^ 2) = 1 := by
  have h : IsCMField.complexConj E (ζ.val : E) = (ζ.val⁻¹ : (𝓞 E)ˣ) := by
    rw [IsCMField.complexConj_torsion]
    simpa only [zpow_neg_one] using (NumberField.Units.coe_zpow ζ.val (-1)).symm
  have hi := B.anti_mem ((ζ.val : 𝓞 E) - ↑ζ.val⁻¹) (by
    change IsCMField.complexConj E ((ζ.val : E) - (ζ.val⁻¹ : (𝓞 E)ˣ)) =
      -((ζ.val : E) - (ζ.val⁻¹ : (𝓞 E)ˣ))
    rw [← h, map_sub, IsCMField.complexConj_apply_apply, neg_sub])
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hi
  rw [map_sub, sub_eq_zero] at he
  rw [sq, map_mul]
  nth_rw 1 [he]
  rw [← map_mul, Units.inv_mul, map_one]

theorem residue_of_prime_order (B : Axis E) (ζ : torsion E) {l : ℕ} (hl : l.Prime)
    (ho : orderOf (ζ ^ 2) = l) : residuePrime B.w = l := by
  have h : orderOf ((ζ.val : 𝓞 E) ^ 2) = l := by
    rw [← Subgroup.orderOf_coe, Subgroup.coe_pow, ← orderOf_units, Units.val_pow_eq_pow_val] at ho
    exact ho
  have hp : IsPrimitiveRoot ((ζ.val : 𝓞 E) ^ 2) l := h ▸ IsPrimitiveRoot.orderOf _
  have he := congrArg (Ideal.Quotient.mk B.w.asIdeal) (hp.geom_sum_eq_zero hl.one_lt)
  simp only [map_sum, map_pow, show Ideal.Quotient.mk B.w.asIdeal (ζ.val : 𝓞 E) ^ 2 = 1 by
    rw [← map_pow, B.square_mod], one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, map_zero] at he
  let : Fact l.Prime := ⟨hl⟩
  apply residuePrime_eq_of_natCast_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact he

theorem torsion_square (C : Axis E) (hne : residuePrime B.w ≠ residuePrime C.w)
    (ζ : torsion E) : ζ ^ 2 = 1 := by
  by_contra h
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  let η := ζ ^ (orderOf (ζ ^ 2) / l)
  have hη : orderOf (η ^ 2) = l := by
    unfold η
    rw [pow_right_comm]
    exact orderOf_pow_orderOf_div (orderOf_pos _).ne' hd
  exact hne ((B.residue_of_prime_order η hl hη).trans (C.residue_of_prime_order η hl hη).symm)

theorem torsion_eq_two (C : Axis E) (hne : residuePrime B.w ≠ residuePrime C.w) :
    torsionOrder E = 2 := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := torsion E)
  have hd : torsionOrder E ∣ 2 := by
    rw [torsionOrder, ← hζ, orderOf_dvd_iff_pow_eq_one]
    exact B.torsion_square C hne ζ
  exact Nat.dvd_antisymm hd (NumberField.Units.even_torsionOrder E).two_dvd

end Axis

variable {K : Type u} [Field K] [NumberField K] [Algebra K E] {p : FinitePlace K}

/-- A second odd-order place with a different residue characteristic.
The square roots witnessing odd order need not be the same. -/
structure SecondPrime (E : Type v) [Field E] [NumberField E] [Algebra K E] (p : FinitePlace K) where
  other : FinitePlace K
  distinct : residuePrime p ≠ residuePrime other
  radical : Radical E other

omit [IsCMField E] in
theorem residue_eq (p : FinitePlace K) (q : FinitePlace E) [q.asIdeal.LiesOver p.asIdeal] :
    residuePrime q = residuePrime p := by
  have := Ideal.LiesOver.trans q.asIdeal p.asIdeal (rationalPlace p).asIdeal
  have h : rationalPlace q = rationalPlace p :=
    HeightOneSpectrum.ext (Ideal.over_def q.asIdeal (rationalPlace p).asIdeal).symm
  exact congrArg (fun r => (Rat.HeightOneSpectrum.primesEquiv r : ℕ)) h

variable [IsTotallyReal K] [Algebra.IsQuadraticExtension K E]

theorem Radical.torsion_eq_two (R : Radical E p) (S : SecondPrime E p) : torsionOrder E = 2 := by
  let : R.axis.w.asIdeal.LiesOver p.asIdeal := R.liesOver
  let : S.radical.axis.w.asIdeal.LiesOver S.other.asIdeal := S.radical.liesOver
  apply R.axis.torsion_eq_two S.radical.axis
  rw [residue_eq p R.axis.w, residue_eq S.other S.radical.axis.w]
  exact S.distinct

end Langlands.Endoscopy.Real.ProductGlobalization.CM
