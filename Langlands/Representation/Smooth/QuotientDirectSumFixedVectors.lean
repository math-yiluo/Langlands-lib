import Langlands.Representation.Smooth.Definitions
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Defs

/-! # Fixed vectors in direct sums of representations on quotient modules

For a family of submodules `p i ⊆ M i` over a ring, Mathlib gives each quotient `M i ⧸ p i`
both an additive monoid structure `Submodule.Quotient.addCommMonoid` and an additive group
structure `Submodule.Quotient.addCommGroup`, and instance search for `AddCommMonoid (M i ⧸ p i)`
finds the first. The additive group structure `DirectSum.instAddCommGroup` on `⨁ i, M i ⧸ p i`
is stated for the direct sum built from the second, so instance search does not find an additive
group structure on the direct sum `⨁ i, M i ⧸ p i` built from the first, which is the one
`Representation.directSum` produces. This file supplies it and names the fixed vectors of a
direct sum of representations on quotient modules:

* `quotientDirectSumAddCommGroup`: the additive group structure on `⨁ i, M i ⧸ p i`, whose
  additive monoid structure is the direct sum of the `Submodule.Quotient.addCommMonoid (p i)`;
* `quotientDirectSumFixedVectors σ H`: the `H`-fixed vectors `fixedVectors` of
  `Representation.directSum σ` for representations `σ i` on `M i ⧸ p i`.
-/

namespace Langlands

universe uR uG uι uM

/-- The additive group structure on the direct sum `⨁ i, M i ⧸ p i` of quotient modules, as a
direct sum of the additive monoids `Submodule.Quotient.addCommMonoid (p i)`. Its addition and
zero are those of `DirectSum.instAddCommMonoid`; its negation, subtraction and integer
multiples are those of `DirectSum.instAddCommGroup` for the quotient groups
`Submodule.Quotient.addCommGroup (p i)`. -/
instance quotientDirectSumAddCommGroup {R : Type uR} {ι : Type uι} [Ring R]
    {M : ι → Type uM} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, Submodule R (M i)) : AddCommGroup (DirectSum ι fun i => M i ⧸ p i) :=
  { (inferInstance : AddCommMonoid (DirectSum ι fun i => M i ⧸ p i)),
    (DirectSum.instAddCommGroup (β := fun i => M i ⧸ p i) :
      AddCommGroup (DirectSum ι fun i => M i ⧸ p i)) with }

/-- The vectors fixed by the subgroup `H` in the direct sum `⨁ i, M i ⧸ p i` of a family of
representations `σ i` of `G` on quotient modules `M i ⧸ p i`: the submodule
`fixedVectors (Representation.directSum σ) H`, for the additive group structure
`quotientDirectSumAddCommGroup p`. -/
noncomputable abbrev quotientDirectSumFixedVectors {R : Type uR} {G : Type uG} {ι : Type uι}
    [CommRing R] [Group G] {M : ι → Type uM} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {p : ∀ i, Submodule R (M i)} (σ : ∀ i, Representation R G (M i ⧸ p i))
    (H : Subgroup G) : Submodule R (DirectSum ι fun i => M i ⧸ p i) :=
  @fixedVectors R G _ _ _ (quotientDirectSumAddCommGroup p) _ (Representation.directSum σ) H

end Langlands
