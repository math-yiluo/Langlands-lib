# The Galois criterion over a strictly Henselian trait from echelon two

`Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianReductionStatement`
is the implication

- `StrictHenselianEchelonTwoInertiaStatement.{u}` (an open subgroup of
  inertia acts on the rational Tate module unipotently of echelon two,
  SGA 7 I, Exposé IX, Corollaire 3.7), and
- `StrictHenselianEchelonTwoSemiabelianStatement.{u}` (inertia of echelon
  two implies semiabelian reduction, Exposé IX, Proposition 3.5,
  (iv) ⇒ (i)),

together imply `StrictHenselianUnipotentInertiaSemiabelianStatement.{u}`
(unipotent inertia implies semiabelian reduction, Exposé IX,
Corollaire 3.8, (vi) ⇒ (i)), all over a strictly Henselian discrete
valuation ring and at the same universe `u`. The module proves it, as the
theorem `strictHenselianUnipotentInertiaSemiabelianReduction`.

## Linear algebra

Two lemmas hold in an arbitrary ring `R`.

- `isUnit_geom_sum_of_isNilpotent_sub_one`: if `x - 1` is nilpotent and the
  natural number `m` is a unit in `R`, then
  `∑ i ∈ Finset.range m, x ^ i = 1 + x + ⋯ + x ^ (m - 1)` is a unit. The proof
  writes `x ^ i - 1 = (x - 1) (1 + x + ⋯ + x ^ (i - 1))` (`mul_geom_sum`),
  so the geometric sum is `m + (x - 1) Q` with `Q` a sum of powers of `x`.
  The element `(x - 1) Q` is nilpotent because `x - 1` is nilpotent and
  commutes with `Q`, and a unit plus a nilpotent element commuting with it
  is a unit (`IsNilpotent.isUnit_add_left_of_commute`).
- `sub_one_mul_sub_one_eq_zero_of_pow`: if `x - 1` and `y - 1` are
  nilpotent, `m` and `n` are units in `R`, and
  `(x ^ m - 1) (y ^ n - 1) = 0`, then `(x - 1) (y - 1) = 0`. Indeed
  `x ^ m - 1 = P (x - 1)` (`geom_sum_mul`) and `y ^ n - 1 = (y - 1) Q`
  (`mul_geom_sum`), with `P` and `Q` the geometric sums, so
  `P ((x - 1) (y - 1)) Q = 0`; both are units by the first lemma, and
  cancelling them gives the claim.

## Proof of the reduction

Assume the two premises and let `W`, `L`, `A`, `N` and `ℓ` be as in the
target, with every element of the finite étale fundamental group of
`Spec L` acting unipotently on the rational `ℓ`-adic Tate module at every
geometric point. The second premise gives semiabelian reduction once
`(ρ g - 1) (ρ h - 1) = 0` for all geometric points `s`, witnesses `hu`, and
elements `g` and `h`, where `ρ` is
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`.

Fix such data. The first premise gives an open subgroup `H` of
`FundamentalGroup s (geometricFiberFinite s)` on which this identity
holds. The fundamental group is a compact topological group (the
instances behind `fundamentalGroup_compact` and
`fundamentalGroup_isTopologicalGroup`), so Mathlib's instance for open
subgroups of compact groups makes the quotient by `H` finite, and
`Subgroup.index_ne_zero_of_finite` shows that `H` has nonzero index.
By `Subgroup.exists_pow_mem_of_index_ne_zero` there are `m > 0` and
`n > 0` with `g ^ m` and `h ^ n` in `H`.

Composing `ρ` with `LinearEquiv.automorphismGroup.toLinearMapMonoidHom`
gives a monoid homomorphism into the `ℚ_ℓ`-linear endomorphisms of the
rational Tate module, so `ρ (g ^ m)` is the `m`-th power of `ρ g` there, and
likewise for `h`. Thus `((ρ g) ^ m - 1) ((ρ h) ^ n - 1) = 0`. Every
positive natural number is a unit in this endomorphism ring, as the image
of a nonzero element of the field `ℚ_ℓ` under the algebra map. The
hypothesis of the target makes `ρ g - 1` and `ρ h - 1` nilpotent, and
`sub_one_mul_sub_one_eq_zero_of_pow` gives `(ρ g - 1) (ρ h - 1) = 0`.

## Relation to the sources

SGA 7 I, Exposé IX (Grothendieck, *Modèles de Néron et monodromie*, Lecture
Notes in Mathematics 288, 1972), in the registered transcription, proves
the implication (vi) ⇒ (i) of Corollaire 3.8 from Corollaire 3.7 and
Proposition 3.5 as follows. If a group `I` acts unipotently on a
finite-dimensional vector space `E` over a field of characteristic zero and
a subgroup `I'` of finite index acts with echelon `m`, then `I` acts with
echelon `m`: the algebraic subgroup of `GL(E)` defined by `I'` has finite
index in the one defined by `I`, which is unipotent and hence connected in
characteristic zero, so the two coincide.

The Lean proof replaces that argument, for echelon two, by the elementary
identity above, which needs only that `I` acts unipotently, that every
element has a positive power in `I'`, and that the integers `m` and `n`
are invertible. The open subgroup of Corollaire 3.7 has finite index
because the inertia group is profinite.
