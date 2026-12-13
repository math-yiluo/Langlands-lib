# From uniform character bounds to bifinite coefficients of connected limits

`connectedLimitCoefficientReduction` proves
`ConnectedLimitCoefficientReductionStatement` at universes `u`, `v`, `w`.
It deduces `ConnectedIrreducibleLimitCoefficientsStatement` from two inputs.

* `ConnectedLimitCharacterBoundStatement` supplies a regular character
  representative whose numerator, using the square root of the absolute
  Weyl discriminant, is uniformly bounded on the regular set.
* `WeylDiscriminantCompactAverageStatement` for connected groups controls
  the compact average of the inverse denominator almost everywhere by a
  constant times the spherical function $\Xi$.

The conclusion means that for each irreducible Hilbert realization of a
connected limit of discrete series, each $K$-bifinite coefficient with a
$K$-finite vector and continuous functional belongs on $⁰G$ to $L^p$ for
every real $p>2$. The Hilbert norm need not be invariant. The reduction
does not require nondegeneracy of the limit parameter.

## Mathematical origin

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26(a)
and its proof, printed pp. 460–462, use a character bound on all Cartans and
Theorem 12.23, printed p. 456. The coefficient condition is that of Theorem
8.53(a), printed p. 260. Here a direct argument using compact averages gives
the coefficient estimate from the two stated inputs. The reduction leaves
both inputs as hypotheses.

## Implemented proof

`bifinite_bound_of_character` works for an irreducible admissible Hilbert
representation on a full slice with trivial split Lie component. Choose
normalized Haar measure on $K$ and Iwasawa coordinates. The Borel measurable
structure used for the compact average agrees with the one inherited from
the ambient group. For the given coefficient $f$,
`CompactCompression.exists_reproducing_average` produces a continuous
left-finite weight $a$ whose average $P$ has finite rank and satisfies
$f(g)=\ell(P\pi(g)Px)$.

Enlarge the character constant $B$ to $B+1$ to make it positive. With $M$
the compact average constant, `CompactCompression.traceFunction_bound`
gives a trace estimate by $\|a\|_\infty(B+1)M\Xi(g)$. The spherical weight
translation estimate at exponent zero gives compact translation control
for $\Xi$. The finite-dimensional argument of
`CompactCompression.coefficient_bound` transfers the trace estimate to
$|f(g)|\le C\Xi(g)$ for some $C\ge0$.

Finally connectedness gives inner type. The compact Cartan in the limit
parameter gives the full slice and trivial split Lie component. Admissibility
follows from `isAdmissibleLC_of_isLimitOfDiscreteSeries`. Apply the preceding
estimate using the given character bound. The coefficient is continuous,
$\Xi$ is positive, and `sphericalXiLp` supplies its $L^p$ integrability for
$p>2$. The norm comparison `MemLp.of_le_mul` completes the deduction.
