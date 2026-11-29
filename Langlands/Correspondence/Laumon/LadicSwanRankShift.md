# Restriction of a rank-shifting map to ℓ-adic Swan strata

`ladicSwanRankShiftEquiv` works over a nonarchimedean local field `K`, with
a specified separable closure `Ω` and a prime `ℓ` different from the
residue characteristic. Its domain and codomain consist of the genuine
irreducible ℓ-adic classes of ranks `k + 1` and `k + s + 1`, respectively,
with the same natural Swan exponent `s` at the supplied embedding
`PadicAlgCl ℓ →+* ℂ`.

`IrreducibleLadicClassesByRank` is the disjoint union of the positive-rank
class spaces. The inputs are an injective self-map of this union,
the identity `rank F(V) = rank V + sw V` and real Swan preservation on
a pair of representatives of each source class and its image, and a
preimage for every class with a representative whose slope support
lies strictly below one.
`TransportedLadicSwanStatement` supplies the comparison of the real Swan
conductor with `LadicHasSwan`. A local hypothesis gives the singleton slope
support formula for continuous, finite-model, irreducible representations
of `Ω ≃ₐ[K] Ω`.

The formulas send the source rank and Swan into the target stratum. If
a target class has rank `k + s + 1` and Swan `s`, its single slope is
`s / (k + s + 1) < 1`, so it has a preimage under the supplied map.
The formulas force the preimage Swan to be `s` and its rank to be `k + 1`.
The input injection proves injectivity on the strata. The resulting
equivalence carries a certificate that its values agree with the
supplied map on the genuine representation classes. This argument also
allows `s = 0`.

`exists_ladicSwanRankShiftEquiv_of_twist` assumes that the class map
commutes with the given action of unramified characters. The source
Swan predicate is twist-invariant by `TransportedLadicSwanStatement`.
The two values being compared then agree in the disjoint union
by equivariance of the original map and the certificate of the
restriction. Both have the target rank, so their components in that
rank agree.

Laumon (1987), (2.1.2.4)–(2.1.2.5), p. 152, gives the slope
decomposition and Swan sum. Théorème (2.4.3)(i) b)–c), p. 163, gives
the Fourier formulas and the essential image below slope one.
Henniart (1988), §4.3, p. 510, applies those formulas to the irreducible
classes of fixed Swan exponent and uses compatibility with unramified
twists. The restriction is derived from the numerical identities and
the indicated range of the class map.

The registered sources are Laumon's *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, `laumon-1987-fourier-weil`,
and Henniart's *La conjecture de Langlands locale numérique pour GL(n)*,
`henniart-1988-numerical`.
