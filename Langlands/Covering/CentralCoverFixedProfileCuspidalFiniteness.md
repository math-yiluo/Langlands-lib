# Fixed-profile cuspidal finiteness on a finite central covering

`CoverFixedProfileCuspidalFinitenessStatement` concerns a finite central
covering of the adelic points of a connected reductive group \(G\) over a
number field \(F\), with a rational splitting, a closed matrix
representation of positive rank, and the supplied archimedean smooth
dimension and differential commutator. It first chooses one standard
parabolic family and compatible radical lifts. A subspace of smooth,
rational-invariant, moderately growing functions is finite-dimensional
if its proper constant terms for that family vanish and it has a common
right finite level, a common cofinite ideal in the complex archimedean
enveloping center that annihilates its functions, and a common
finite-dimensional space of right profiles on the full preimage of a
maximal compact subgroup of \(G(F_\infty)\).

The central quotient estimate selects finitely many central derivatives
whose supremum on the lifted norm-one subgroup controls the original
function everywhere by a fixed polynomial height bound. These derivatives
retain the fixed level, rational invariance and cuspidality. For an
individual function, apply the interior estimate and norm-one rapid decay
to its moderate growth bound. This proves that the supremum is finite.
Apply the interior estimate and rapid decay again using the uniform
polynomial bound from the central quotient estimate. Outside a compact
height sublevel, the derivatives at the chosen norm-one representatives
are bounded by half their supremum.

Inside that sublevel, compact oscillation at fixed level allows finitely
many evaluations of the central derivatives to control them with an error
at most half the same supremum. If all those evaluations vanish, the
supremum is zero by rational invariance, and the central quotient estimate
then forces the original function to vanish. The finite family of
evaluations thus defines an injective linear map to a finite-dimensional
space.

This transfers the boundedness proof of cuspidal finiteness from
`GroupSchemeFixedProfileCuspidalFiniteness` to the finite central covering.
The argument uses the norm-one specialization of the relative decay
estimate of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §7.4.
