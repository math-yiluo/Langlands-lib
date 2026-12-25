# Proof of the induced slice properties

The theorem `inducedSlice` proves `InducedSliceStatement` from the module
`Langlands.Stabilization.Spectral.InducedSlice`.

**Separability.** The measure `X.measure` defining the induced norm is
`inducedL2Measure`, the weighted product of the probability measure on the
compact group and the measure on the rational quotient of the Levi. It is
s-finite, so the ambient space `Lp ℂ 2 X.measure` of complex square-integrable
functions is second countable. The Hilbert space `X.Space` is a closed subspace of it, hence it is
separable.

**The central lift.** The private lemma `centralLift` lifts a point $z$ of the
canonical split centre of $G$ to a point $a$ of the canonical split centre of
the Levi $M$ whose image under $M \to P \to G$ is $z$ and whose half-modulus
`parameterPower F X.P (halfModulusParameter F X.P)` is one. Write $z$ as the
image of a positive point $x$ of the canonical split torus $Z$ of $G$. The
compatible root presentation of the parabolic supplies a cocharacter whose
centralizer is represented by the Levi, so the central inclusion $Z \to G$
factors as a central map $j : Z \to M$ followed by $M \to P \to G$
(`Dynamic.centralizerFactor`). By the universal property of the split component
of $M$, the map $j$ factors through it, and functoriality of positive real
points (`PositiveRealTorus.map_intrinsicSubgroup_le`) places $a = j(x)$ in the
canonical split centre of $M$. Since the composite $Z \to P$ is central in $G$,
`parameterPower_halfModulus_map_of_isCentral` shows that the half-modulus of
the image of $a$ in $P$ is one.

**Triviality of the action.** Let $Y$ be a realization of the action twisted by
$\xi$, and let $z$ be in the canonical split centre with $\xi(z) = 1$. For a
realized form $x$, equivariance of evaluation identifies the evaluation of the
translate of $x$ by $z$ with $g \mapsto \phi(g z)$, where $\phi$ is the
evaluation of $x$. As $z$ is central, $\phi(gz) = \phi(zg)$. The central
transformation law of the section model (`Y.model.central`), applied to the
lift $a$ of $z$, gives $\phi(zg) = \xi(z)\,\delta(a)\,\phi(g)$ with $\delta$ the
half-modulus. Both factors are one, by the hypothesis on $\xi$ and by the
choice of $a$. Injectivity of evaluation then shows that the action of $z$
fixes every realized form. The twisted action is isometric
(`norm_characterTwist`), hence continuous, and the realized forms are dense, so
the action of $z$ is the identity on the whole space.
