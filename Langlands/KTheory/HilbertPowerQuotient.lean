import Langlands.GaloisCohomology.Field.KummerSequence

/-!
# Pairings of field units modulo powers

A bimultiplicative pairing `Fˣ × Fˣ → μₙ(F)`, written as `Fˣ →* Fˣ →* rootsOfUnity n F`,
factors in both arguments through `Langlands.GaloisCohomology.UnitsModPow F n`, the
quotient `Fˣ/Fˣⁿ`: evaluating at an `n`-th power `aⁿ` gives the `n`-th power of a value
in `μₙ(F)`, which is one. The construction applies, for instance, to the bimultiplicative
`n`-th power norm residue pairing of a local field in Milnor, *Introduction to Algebraic
K-Theory* (1971), Remark 15.10, p. 152 (`milnor-1971-introduction-algebraic-k-theory`),
which is defined there on `Fˣ × Fˣ`.
-/

namespace Langlands.KTheory

open Langlands.GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)

variable {F : Type*} [Field F]

/-- A homomorphism from `Fˣ` to homomorphisms with values in `rootsOfUnity n F` factors
through `Fˣ/Fˣⁿ`: the image of `aⁿ` is the pointwise `n`-th power of the image of `a`,
and every value in `rootsOfUnity n F` has `n`-th power one. -/
private def quotientFirst {G : Type*} [MulOneClass G] (n : ℕ)
    (s : Fˣ →* G →* rootsOfUnity n F) :
    UnitsModPow F n →* G →* rootsOfUnity n F :=
  QuotientGroup.lift (unitsPow F n) s <| by
    intro u hu
    obtain ⟨a, rfl⟩ := mem_unitsPow.mp hu
    apply MonoidHom.mem_ker.mpr
    change s (a ^ n) = 1
    rw [map_pow]
    ext1 b
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    exact Subtype.ext (s a b).property

/-- The bimultiplicative pairing on `Fˣ/Fˣⁿ` induced by a bimultiplicative pairing
`s : Fˣ × Fˣ → μₙ(F)`. It is obtained by descending `s` to the quotient in the first
argument, then descending the flipped pairing in the other argument. -/
def pairingOnUnitPowerQuotient (n : ℕ) (s : Fˣ →* Fˣ →* rootsOfUnity n F) :
    UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F :=
  let left : UnitsModPow F n →* Fˣ →* rootsOfUnity n F := quotientFirst n s
  let right : UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F :=
    quotientFirst (F := F) (G := UnitsModPow F n) n left.flip
  right.flip

/-- On the classes of two units, the induced pairing is the original pairing of the
units. -/
@[simp]
theorem pairingOnUnitPowerQuotient_mk (n : ℕ) (s : Fˣ →* Fˣ →* rootsOfUnity n F)
    (a b : Fˣ) :
    pairingOnUnitPowerQuotient n s (a : UnitsModPow F n) (b : UnitsModPow F n) = s a b :=
  rfl

/-- A pairing on `Fˣ/Fˣⁿ` whose value on the classes of any two units is the value of `s`
on those units is the induced pairing `pairingOnUnitPowerQuotient n s`. -/
theorem eq_pairingOnUnitPowerQuotient {n : ℕ} {s : Fˣ →* Fˣ →* rootsOfUnity n F}
    {t : UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F}
    (ht : ∀ a b : Fˣ, t (a : UnitsModPow F n) (b : UnitsModPow F n) = s a b) :
    t = pairingOnUnitPowerQuotient n s := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a => ?_)
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ?_)
  exact (ht a b).trans (pairingOnUnitPowerQuotient_mk n s a b).symm

end Langlands.KTheory
