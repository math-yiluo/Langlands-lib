import Langlands.MathlibBase
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Ring.GeomSum
import WeilConjectures.CategoryTheory.DerivedCategory.AlgebraicClosureColimit
import WeilConjectures.NumberTheory.Padics.IntegersResidueField

/-!
# Integral coefficients for a finite-field additive character

The values of an additive character of a finite field lie in a finite subextension
of `ℚ̄_ℓ`. They have finite multiplicative order, so they belong to the integers of
that subextension. If `ℓ` differs from the field characteristic, reduction preserves
nontriviality.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

open PadicAlgCl

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The residue character, with coefficients in the universe of the étale module category. -/
def reduceIntegralAddChar (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (χ : AddChar k (integers ℓ E.1)) :
    AddChar k (ULift.{u + 1} (integersResidueField ℓ E.1)) :=
  (ULift.ringEquiv.symm.toRingHom.comp (integersResidue ℓ E.1)).toMonoidHom.compAddChar χ

omit [Fintype k] in
private theorem addChar_pow_ringChar {R : Type*} [Monoid R] (χ : AddChar k R) (x : k) :
    χ x ^ ringChar k = 1 := by
  rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, χ.map_zero_eq_one]

/-- A nontrivial additive character in characteristic different from `ℓ` has a lift to
the integers of a finite coefficient field with nontrivial residue character. -/
theorem exists_integralAddChar [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    ∃ (E : PadicAlgCl.FiniteIntermediateField ℓ) (χ : AddChar k (integers ℓ E.1)),
      (∀ x, algebraMap E.1 (PadicAlgCl ℓ) (χ x : E.1) = ψ x) ∧
      IsUnit (Fintype.card k : integers ℓ E.1) ∧
      ∃ c : k, IsUnit (reduceIntegralAddChar ℓ E χ c - 1) := by
  classical
  obtain ⟨E, _, hE⟩ :=
    PadicAlgCl.exists_le_forall_mem ℓ ⟨⊥, inferInstance⟩ (Finset.univ.image ψ)
  let χE : k → E.1 := fun x ↦ ⟨ψ x, hE _ (Finset.mem_image_of_mem ψ (Finset.mem_univ x))⟩
  let val : k → integers ℓ E.1 := fun x ↦ ⟨χE x, by
    rw [mem_integers_iff]
    change ‖ψ x‖₊ ≤ 1
    have hfin : IsOfFinOrder (ψ x) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨ringChar k, (CharP.prime_ringChar k).pos, addChar_pow_ringChar ψ x⟩
    exact_mod_cast hfin.norm_eq_one.le⟩
  let χ : AddChar k (integers ℓ E.1) := {
    toFun := val
    map_zero_eq_one' := Subtype.ext (Subtype.ext (ψ.map_zero_eq_one))
    map_add_eq_mul' := fun x y ↦ Subtype.ext (Subtype.ext (ψ.map_add_eq_mul x y)) }
  have hres : ringChar (integersResidueField ℓ E.1) = ℓ :=
    CharP.ringChar_of_prime_eq_zero Fact.out (natCast_eq_zero_integersResidueField ℓ E.1)
  have hp : (ringChar k : integersResidueField ℓ E.1) ≠ 0 := by
    intro h
    have hd := ringChar.dvd h
    rw [hres] at hd
    exact (Fact.out : ringChar k ≠ ℓ) (((Nat.dvd_prime (CharP.prime_ringChar k)).mp hd).resolve_left
      (Fact.out : ℓ.Prime).ne_one).symm
  refine ⟨E, χ, fun _ ↦ rfl, ?_, ?_⟩
  · obtain ⟨n, _, hn⟩ := FiniteField.card k (ringChar k)
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change integersResidue ℓ E.1 (Fintype.card k : integers ℓ E.1) ≠ 0
    rw [map_natCast, hn, Nat.cast_pow]
    exact pow_ne_zero _ hp
  · obtain ⟨c, hc⟩ := not_forall.mp (mt AddChar.eq_one_iff.mpr hψ)
    have hne : χ c ≠ 1 := fun h ↦ hc (congrArg (fun z : integers ℓ E.1 ↦
      algebraMap E.1 (PadicAlgCl ℓ) (z : E.1)) h)
    have hs : ∑ i ∈ Finset.range (ringChar k), χ c ^ i = 0 := by
      have h := geom_sum_mul (χ c) (ringChar k)
      rw [addChar_pow_ringChar, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
    have hn : integersResidue ℓ E.1 (χ c) ≠ 1 := by
      intro hz
      have h := congrArg (integersResidue ℓ E.1) hs
      simp [map_sum, hz] at h
      exact hp h
    refine ⟨c, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_)⟩
    exact fun h ↦ hn (congrArg (ULift.ringEquiv : ULift.{u + 1}
      (integersResidueField ℓ E.1) ≃+* _) h)

end Langlands.Henniart.Laumon
