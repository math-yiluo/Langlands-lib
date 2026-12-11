# Localization of the Weyl character pairing

`integral_mul_regularCharacter_eq_setIntegral_cartanRegularConjugates` reduces
the integral of `f Θ` on the norm-one group to the set of regular conjugates
of the Cartan subgroup attached to the inducing parabolic. It assumes
integrability, the support property of the induced regular character, and
vanishing of the orbital integrals of `f` on every regular Cartan class of
larger split rank.

The proof uses the finite Cartan representatives of `CartanFrameCompact`.
It conjugates them to θ-stable representatives and takes the finite image of
their regular conjugate sets, including the attaching Cartan's set. The sets
are measurable and pairwise disjoint and cover the regular elements, which
have full Haar measure. This expresses the pairing as the sum of the
pairings on these sets. In larger split rank, the single-Cartan Weyl
formula makes every term vanish by the orbital hypothesis. In smaller
or equal split rank, `splitRank_le_and_conj_of_conj_mem_levi` shows that
every class other than the attaching class misses all conjugates of the
Levi, so the support property makes its pairing zero.

This is the Cartan-class restriction in the Fourier coefficient argument
of S14.7. It combines Weyl integration and the induced character support
property, as in Knapp, *Representation Theory of Semisimple Groups* (1986),
Chapter X, §3, pp. 347–353, with the Cartan rank comparison for the
attached Levi.
