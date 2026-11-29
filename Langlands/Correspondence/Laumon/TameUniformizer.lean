import Langlands.Correspondence.Laumon.Completion
import WeilConjectures.FieldTheory.TameLaurentSeries

/-! # Irreducibility of the uniformizer binomial over the unramified end field -/

noncomputable section

universe u

open Polynomial IntermediateField

namespace Langlands.Henniart.Laumon

private def laurentCoefficientMap {k F : Type u} [Field k] [Field F] (f : k →+* F) :
    LaurentSeries k →+* LaurentSeries F := by
  refine IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.map f)) ?_
  intro a b hab
  apply PowerSeries.map_injective f f.injective
  exact HahnSeries.ofPowerSeries_injective hab

private theorem laurentCoefficientMap_apply {k F : Type u} [Field k] [Field F] (f : k →+* F)
    (a : PowerSeries k) :
    laurentCoefficientMap f (algebraMap (PowerSeries k) (LaurentSeries k) a) =
      algebraMap (PowerSeries F) (LaurentSeries F) (PowerSeries.map f a) :=
  IsFractionRing.lift_algebraMap _ a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Over the end field with all algebraic constants adjoined, `T^n - t` is irreducible for
every positive `n`. Embed that field in Laurent series with algebraically closed coefficients
and descend Eisenstein irreducibility from there. -/
theorem endUnramified_irreducible_X_pow_sub_C (k : Type u) [Field k] {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n - C (endUnramifiedInclusion k (endUniformizer k .zero))) := by
  let A := AlgebraicClosure k
  let B := LaurentSeries A
  let D := AlgebraicClosure B
  let c : LaurentSeries k →+* B := laurentCoefficientMap (algebraMap k A)
  let i : endField k →+* B := c.comp (endField k).val.toRingHom
  let : Algebra (endField k) B := i.toAlgebra
  let : Algebra k (endGenericClosure k) := endClosureConstantAlgebra k
  let j : endGenericClosure k →ₐ[endField k] D := IsAlgClosed.lift
  let b : B →ₐ[endField k] D := IsScalarTower.toAlgHom (endField k) B D
  have hconstants : (algebraMap A D).comp (algebraMap k A) =
      j.toRingHom.comp (algebraMap k (endGenericClosure k)) := by
    ext a
    change algebraMap A D (algebraMap k A a) = j (algebraMap (endField k)
      (endGenericClosure k) ((endRing k).subtype (endConstantHom k a)))
    rw [j.commutes]
    have ha : (((endRing k).subtype (endConstantHom k a) : endField k) : LaurentSeries k) =
        algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C a) :=
      algebraMap_ratFunc_algebraMap k a
    change algebraMap B D (algebraMap A B (algebraMap k A a)) =
      algebraMap B D (c (((endRing k).subtype (endConstantHom k a) : endField k) : LaurentSeries k))
    rw [ha, show c = laurentCoefficientMap (algebraMap k A) from rfl,
      laurentCoefficientMap_apply, PowerSeries.map_C]
    congr 1
  have hle : endUnramifiedField k ≤ b.fieldRange.comap j := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    have ha' : IsIntegral k a := ha
    have hj : IsIntegral A (j a) :=
      IsIntegral.map_of_comp_eq (algebraMap k A) j.toRingHom hconstants ha'
    have hbot : algebraicClosure A D = ⊥ :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
    have hmem : j a ∈ algebraicClosure A D := hj
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp (hbot ▸ hmem)
    exact ⟨algebraMap A B z, hz⟩
  let j' : endUnramifiedField k →ₐ[endField k] b.fieldRange :=
    (j.comp (endUnramifiedField k).val).codRestrict b.fieldRange.toSubalgebra fun x => hle x.property
  let e : endUnramifiedField k →ₐ[endField k] B := b.equivFieldRange.symm.toAlgHom.comp j'
  have ht : e (endUnramifiedInclusion k (endUniformizer k .zero)) =
      algebraMap (PowerSeries A) B PowerSeries.X := by
    change e (algebraMap (endField k) (endUnramifiedField k) (endUniformizer k .zero)) = _
    rw [e.commutes]
    change c (algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X) = _
    rw [algebraMap_ratFunc_X k]
    change laurentCoefficientMap (algebraMap k A)
      (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X) = _
    rw [laurentCoefficientMap_apply, PowerSeries.map_X]
  refine Monic.irreducible_of_irreducible_map e.toRingHom _ (monic_X_pow_sub_C _ hn) ?_
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ht] using
    (PowerSeries.irreducible_X_pow_sub_C_X_of_ne_zero (K := A) (F := B) hn)

section Roots

variable (k : Type u) [Field k]

local notation "t₀" => ((endUniformizer k FourierEnd.zero : endRing k) : endField k)
local notation "t" => algebraMap (endField k) (endGenericClosure k) t₀

/-- The image of the uniformizer in the separable generic closure is nonzero. -/
theorem endUniformizer_image_ne_zero : t ≠ 0 :=
  (_root_.map_ne_zero _).mpr
    ((_root_.map_ne_zero (algebraMap (RatFunc k) (endField k))).mpr RatFunc.X_ne_zero)

/-- Every prime-to-characteristic root of the uniformizer exists in the separable
generic closure. -/
theorem exists_endUniformizer_root {n : ℕ} (hn : 0 < n) (hp : ¬ ringChar k ∣ n) :
    ∃ x : endGenericClosure k, x ^ n = t := by
  let : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  let c := (endRing k).subtype.comp (endConstantHom k)
  have hnField : (n : endField k) ≠ 0 := by
    rw [← map_natCast c]
    exact (_root_.map_ne_zero c).mpr (fun h => hp ((ringChar.spec k n).mp h))
  have ht₀ : t₀ ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (RatFunc k) (endField k))).mpr RatFunc.X_ne_zero
  have hs := (X_pow_sub_C_separable_iff hn ht₀).mpr hnField
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero
    (algebraMap (endField k) (endGenericClosure k))
    (X ^ n - C t₀) (by simp [degree_X_pow_sub_C hn, hn.ne']) hs
  exact ⟨x, by simpa [eval₂_sub, eval₂_pow, sub_eq_zero] using hx⟩

/-- Roots of unity in the separable generic closure belong to the algebraic constants. -/
theorem endConstants_mem_of_pow_eq_one {n : ℕ} (hn : 0 < n) {z : endGenericClosure k}
    (hz : z ^ n = 1) : z ∈ endConstants k := by
  let : Algebra k (endGenericClosure k) := endClosureConstantAlgebra k
  change IsIntegral k z
  exact IsIntegral.of_pow hn (hz ▸ isIntegral_one)

set_option synthInstance.maxHeartbeats 80000 in
/-- The automorphisms fixing the unramified end field act transitively on the roots
in the separable generic closure of each positive-degree uniformizer binomial. -/
theorem endUniformizer_roots_conjugate {n : ℕ} (hn : n ≠ 0) {x y : endGenericClosure k}
    (hx : x ^ n = t) (hy : y ^ n = t) :
    ∃ g : Gal(endGenericClosure k/endField k),
      g ∈ (endUnramifiedField k).fixingSubgroup ∧ g x = y := by
  let f : (endUnramifiedField k)[X] :=
    X ^ n - C (endUnramifiedInclusion k t₀)
  have hroot {z : endGenericClosure k} (hz : z ^ n = t) : aeval z f = 0 := by
    change aeval z (X ^ n - C (endUnramifiedInclusion k t₀)) = _
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hz
  have hmin : minpoly (endUnramifiedField k) x = f :=
    (minpoly.eq_of_irreducible_of_monic (endUnramified_irreducible_X_pow_sub_C k hn)
      (hroot hx) (monic_X_pow_sub_C _ hn)).symm
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic (R := endUnramifiedField k) x) (hmin ▸ hroot hy)
  refine ⟨g.restrictScalars (endField k), ?_, hg⟩
  exact (mem_fixingSubgroup_iff _ _).mpr (fun z hz => g.commutes ⟨z, hz⟩)

end Roots

end Langlands.Henniart.Laumon
