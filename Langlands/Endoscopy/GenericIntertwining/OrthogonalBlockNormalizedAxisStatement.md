# Normalized values and multiplicativity for block Levis of even orthogonal groups

`OrthogonalBlockNormalizedAxisStatement` concerns tempered parameters.

For every purely imaginary block parameter \(s_0\), the selected
`SameLeviFamily.normalizedValue` satisfies `IsNormalizedValue` on \(S\).
It is the value of a family holomorphic at \(s_0\) that agrees with
\(r^{-1}J\) on an open set dense in a neighborhood of \(s_0\). This
includes points at which the separate factors may be singular. The family
is extended by zero off \(S\times S\).

`SourceAxisLaws` gives the identity on the diagonal and the composition
\[
 R_{T\mid Q}(\pi_{s_0})R_{Q\mid P}(\pi_{s_0})=R_{T\mid P}(\pi_{s_0})
 \qquad(P,Q,T\in S).
\]
The latter is `MultiplicativeOn S`. A proof via the gallery argument needs
both the return product and holomorphic normalized values. Neither is a
hypothesis of this statement.

## The two meromorphic families

The parameter \(s\) has a complex coordinate for each block of the self-dual
matrix shape, including the mirror blocks and the middle block.
The meromorphic families and the quantifier over all purely imaginary points
use this full coordinate space. Opposite blocks have opposite determinant
valuations, and the middle block, when present, has valuation zero. Thus
`unramifiedTwist` uses one difference of coordinates per GL factor.

The compact open subgroup \(K\) satisfies \(G=PK\) for every
\(P\) in `parabolicsWithLevi`, denoted by \(S\). This set uses the actual
parabolic subgroups with their specified radicals and common Levi \(M\).
The assertions concern the Library's normalized smooth inductions
\(I_P(\pi_s)\).

`MeromorphicOn` requires an entire denominator, nonzero somewhere, for
each entry. After clearing it away from its zeros, the transform of each
flat section is a finite sum of flat sections with entire coefficients.
`RealizesOn` identifies the entry with the unnormalized integral on some
nonempty open set, which can depend on the ordered pair. The integration
quotient carries its Borel structure. `IsBaseCharacter` identifies the
character used for the self-dual measure on \(F\) with the base character
of the local factor conventions.

For the scalar family `normalizingFactor`, the separating weights come
from the source nilradical. At a weight \(\beta\) and exponent
\(t=\sum_i s_i\beta(\mathrm{wt}_i)\), the contribution of the specified
continuous Weil–Deligne pair \(A\) is
\[
 \frac{L(t,A)\,\epsilon(t+1/2,A,\psi)}{\epsilon(t,A,\psi)\,L(1+t,A)}.
\]
`pairL` uses geometric Frobenius. The compatibility with GL parameters
uses `GLNormalization.artinMap`, which precomposes the geometric
correspondence with parameter duality, together with the
`artinFactorPair` convention on the pairs.

## The residual orthogonal group

Fix a p-adic field \(F\), a discriminant parameter \(d\), and a flag
`⟨c, none⟩` in dimension \(2m+2\). The first conjunct concerns the special
orthogonal group. The second concerns the full orthogonal group and uses
`Even.fullParabolic` with the structural proof `hf` available from
`Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof`.

In the connected case `IsTemperedBlockLeviParameter` identifies the
inducing model with the GL blocks and a residual \(SO\) constituent.
The nonzero intertwiner into the restriction of a packet member is
injective by the explicit irreducibility hypothesis on \(\sigma\). In
this case a split binary residual group is excluded and is read instead
as a final \(GL_1\) in a wing. For `IsTemperedFullBlockLeviParameter` the
residual representation is a full orthogonal packet member. The map
`eO` identifying its packet group with the concrete group must agree on
the identity subgroup, as matrices, with `eL` for the connected group.
The split binary residual case here retains \(O_2\). Its two standard
lines carry dual characters with direct sum the standard restriction of
the packet parameter, and the weight-zero space has dimension zero.

The valuations and exponents use the residue cardinality of \(F\).
`ExponentsMatch` tests the split center at the image of a uniformizer
in the splitting field where \(\rho^2=d\). `BlockPairs` specifies mixed
tensors and exterior squares on the standard parameter spaces. The
integrals use `evenOrthogonalArthurMeasure` and
`fullOrthogonalArthurMeasure`, respectively.

## Lower-degree inputs

The bound is \(N=2m+2\). `TemperedStandardLiftBelow` and
`ComponentTemperedPacketsBelow` constrain the transfer and packets of
one system `L`. `EvenOrthogonal.MatrixModel.TemperedInductionBelow`
requires uniqueness of the standard class for connected constituents and
their description by discrete representations or tempered induction.
`EvenOrthogonalGenericGlobalizationBelow` supplies generic globalizations
of discrete members on lower-degree connected groups, excluding split
\(SO_2\). `IsLocalGlobalCompatible` relates the localization at the
distinguished place to the same packet system and the identifications
`eL` of its identity subgroups. Both Levi parameter conditions supply
`IsDiscriminantCharacter F d η`. The first conjunct of
`IsGenericGlobalParameter` gives the positive degree of every
constituent in this globalization, as needed for `IsGLParameterOf`.
The split binary torus is accounted for by the GL correspondence.
For a proper block Levi the residual degree is \(N-2\,\mathrm{last}(c)\).
The empty flag needs only the diagonal integral.

## Origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §2.3, pp. 80–87, especially Proposition
2.3.1, gives the connected normalization and (2.3.9). The proof reduces
to discrete data and compares local factors via (2.3.12)–(2.3.16).
For the full group see Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§1.2 and 1.7, pp. 16–17 and 24–25, and
§A.6, p. 151. The reduction to connected groups uses restriction of the
residual representation and the common unipotent radicals. These are
conditional statements. No proof is given in this module.
