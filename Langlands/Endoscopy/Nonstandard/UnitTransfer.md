# The nonstandard Lie algebra unit identity in characteristic zero

`NonstandardUnitStatement` is the nonstandard fundamental lemma for Lie
algebras of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales*, manuscript of 15 May 2006, §4.10, p. 52
(`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`), over
nonarchimedean local fields of characteristic zero whose residue
characteristic exceeds a bound depending only on the rank.

## The data

The triple is a `Triple A B` of [Triple](Triple.md): two quasi-split simply
connected semisimple groups with pinned Borel pairs, the Galois-equivariant
rational map `T.j` on cocharacters, the bijection `T.τ` of simple and positive
roots, and the scales `T.b`, with `T.j` sending the coroot of `τ i` to
`T.b i` times the coroot of `i` (§1.7 (1)). In §1.7 the scales are positive
rationals. Here positivity is the hypothesis `0 < T.b i`. By Lemma 1.7 (ii)
the root and coroot scales coincide, so one scale function suffices.

The two conditions of §4.10 are as follows.

* *The groups are unramified.* For each group the statement takes an
  integral model over the ring of integers `𝒪[F]` whose group scheme is
  reductive (`IsReductive`: smooth and affine, with connected reductive
  geometric fibres). Its group of integral points is the hyperspecial
  subgroup `K_i(𝒪)` of §4.10. The existence of such a model implies that the
  group is unramified.
* *The scales are `p`-adic units.* With `p` the characteristic of the
  residue field, every `T.b i` lies in `ℤ_(p)^×`. This is `RatPrimeUnit p`:
  `p` divides neither the numerator nor the denominator.

`f` and `h` are tests whose functions are the indicators of the hyperspecial
Lie lattices `hyperspecialLattice M₁` and `hyperspecialLattice M₂`
([HyperspecialExponential](../Weighted/HyperspecialExponential.md)), the
characteristic functions of `k_i(𝒪)` in `g_i(F)`. Each lattice is open and
compact in the vector space topology, so tests with these functions exist.

## Measures

Waldspurger equips `G_i(F)` with the unramified Haar measure, which gives
`K_i(𝒪)` mass one. This is the condition `dg.val M₁.integralPoints = 1`, and
likewise for `dh`. The topology and measurable structure on rational points
are those used to define `AmbientHaar` in [TripleTransfer](TripleTransfer.md).
On the centralizers, `LeviTriple.Matches` uses the Lie-normalized measures
transported through `T.lieMap` and the local exponential, following §3.10.

## The conclusion

The identity of §1.7, p. 14, is symmetric in the two groups: `f_1` is a
transfer of `f_2` when the stable orbital integrals agree at corresponding
regular semisimple classes. `LeviTriple.Matches dg dh f h` asserts this at
every regular toral point `X` whose stable class over `F` is nonempty on both
sides, together with the existence of matched measure families and the
absolute convergence of all orbital integrals involved. It is thus the
conjecture of §4.10 in characteristic zero, with fixed measures.

## The bound

The bound `N` depends only on the bound `n` for the ranks of the character
lattices. It is chosen before the field, the triple, the integral models and
every regular parameter, including parameters whose reduction is singular and
nonintegral parameters. The statement places no condition on the absolute
ramification index of `F`. The rank of the character lattice of a
semisimple group is its absolute rank, so the bound applies uniformly to the
pairs `(H_{ε,SC}, H̄_{SC})` of §4.11 (d), (f), whose ranks are at most that
of the ambient group.

The file states the identity and does not prove it.
