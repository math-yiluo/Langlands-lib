# One matching test for a finite family and for the source packet

`Langlands.Endoscopy.Outer.twistedGeneric` proves
[`TwistedGenericStatement`](TwistedGenericStatement.md). For each finite
family, the compact approximation and transfer hypotheses give a single
matching pair with stable value one and a source coset test. The packet
distribution formula holds for that same test even when the family omits
some packet labels.

## The reflection and the regular coefficient

The even index identifies the source rank as $p+q+1$. The packet table
therefore gives kind `evenO` and the standard degree is positive.
Applying [`oddFactors`](OddFactorsProof.md) to the presented tempered
parameter and the component outside `family.plus` gives symplectic
target kinds and zero Arthur elements for all three parameters.

Write $\epsilon$ for the inverse image of the standard reflection under
`M.src`. For $u$ in the pulled-back radical, apply
[`evenWhittaker`](EvenWhittakerProof.md) to its image. Pull the resulting
element back to obtain $v$ with $\epsilon u=v\epsilon$ and
$\chi(v)=\chi(u)$. The source isomorphism also transports the identity
$\epsilon^2=1$. By `M.src_component`, membership in the identity
component would mean determinant one. The standard reflection has
determinant $-1$, so $\epsilon$ lies outside it.

For a member $\pi_j$ of the family, let $V_j$ be its space of Whittaker
functionals and put
$$
 u_j=\operatorname{tr}\bigl(\ell\mapsto\ell\circ\pi_j(\epsilon)
                    \mid V_j\bigr).
$$
Admissibility supplies smoothness. The zero space is finite as a set
and hence finite dimensional. In the other case, finrank one gives
finite dimensionality by `Module.finite_of_finrank_eq_succ`.
Apply [`rodierRestriction`](RodierRestrictionProof.md)
with the compact subgroups, characters and translating elements of the
sequence $R$ in `CompactApproximation`. Its eigenspace condition is
the definition of `R.space`. Eventual bijectivity is thus precisely
`R.Stabilizes` for this representation.

The approximation provides an expansion with an unspecified coefficient.
With stabilization and compatibility,
[`rodierCoefficient`](RodierCoefficientProof.md) gives
the contracted expansion for the singleton family with regular
coefficient `P.D.jacobian` times $u_j$. Evaluating it at `()` for each
$j$ proves the indexed expansion, since `Chart.Expands` permits separate
lower coefficients and thresholds for each member. The source Jacobian
in `LocalLifts` turns this coefficient into $|2|^{-(p+q)}u_j$.

## Choosing and evaluating the triple

Use the two target occurrence sets as the other families. Their
coefficients in `OrdinaryCoefficients` are genericity indicators.
On each side the unique generic occurrence has indicator one. An
indicator at any different occurrence is zero by uniqueness, which
proves `Single` even for a packet indexed with multiplicities.

Apply [`localTest`](LocalTestProof.md) once to these three expansions.
It returns $f,g,k$ with orbital matching and the three families of
full traces, including $u_j$ on $f$. Vanishing of $f$ on the identity
component gives the support condition for $s$. Every target point
belongs to its identity component by `M.pos_component` and
`M.neg_component`, so $g,k$ define connected tests. For this supported
triple `RealizesMatching` converts orbital matching into matching for
the chosen embedding.

Now [`packetDetection`](PacketDetectionProof.md) applies.
Each symplectic index is one and the zero Arthur elements leave the
two connected sums equal to their indicator sums. The product is one.
The source traces give `ActsBy`, including trace zero on a zero
Whittaker space. The same application gives `DetectsOuterGeneric`
whenever the chosen family covers all source packet labels.

## The coset and the packet

By [`outerCosetTrace`](CosetTraceProof.md), support gives a test
$\phi$ on the identity component whose zero extension translated by
$\epsilon$ is $f$. Substituting this equality preserves the matching
pair and all its evaluations. For every irreducible the full trace
becomes the coset trace on $\phi$ with restricted Haar measure.

Unfolding `Spectrum.distribution` gives the reciprocal source index
$1/2$. The zero source Arthur element reduces $s+s_\psi$ to $s$.
Replacing the trace term by term gives
$$
 \Theta_{x,s}(f)=\frac12\sum_j
   \operatorname{sign}_B(x,j,s)\,
   \operatorname{cosetTrace}(\epsilon,\pi_j,\phi).
$$
The individual traces carry no index factor. This computation uses
the pairing as given and requires no character identity.

Finally take the family indexed by all source occurrences. Each of
the two specified occurrences has Whittaker finrank one and every
other occurrence has a subsingleton space. With `TemperedMembers`
this supplies the family hypotheses. Each occurrence covers its own
label, so the detection implication gives
`Tempered.DetectsOuterGeneric` directly.
