# A multiplicity bound for maps into a Jacquet module

Let $D$ be an irreducible complex representation with scalar endomorphisms
and let $J$ have a composition series in which $D$ occurs at most once.
Then any nonzero $q:D\to J$ spans $\mathrm{Hom}(D,J)$.

The proof in `scalar_multiple` takes the quotient $p:J\to J/q(D)$.
Irreducibility makes $q$ injective. By
`jordanHolderShortExactDecomposition`, the multiplicities in $D$ and
$J/q(D)$ sum to at most one. An intertwiner $f:D\to J$ with $pf\ne0$
would embed $D$ also in the quotient. Injective monotonicity and
`irreducibleMultiplicity` would then make the sum at least two. Hence
$pf=0$. Lifting $f$ through $q$ gives a unique map $D\to D$, which is
linear and equivariant by injectivity of $q$. The hypothesis on
endomorphisms makes it scalar.

`of_adjoint` transfers this conclusion along a linear equivalence of Hom
spaces by injectivity and compatibility with scalar multiplication. This
is internal linear algebra for use with `normalizedSecondAdjointness`, where
$J$ is an opposite Jacquet module and $D$ is the inducing tensor. Both
the multiplicity bound and the scalar endomorphism property remain
explicit hypotheses.
