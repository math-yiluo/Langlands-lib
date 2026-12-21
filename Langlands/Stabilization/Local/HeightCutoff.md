# Height cutoffs and imaginary twists of the trace

The proof of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.4(5), printed p. 943 (PDF p. 383), uses Fourier
transformation to test support at one ambient height by imaginary twists.
`Spectral.HeightCutoffStatement` is the calculation for an individual twisted
trace in group coordinates.

Let $G$ be a Hausdorff locally compact totally disconnected group, equipped
with its Borel structure and Haar measure. Write $H:G\to\Lambda$ for a locally
constant homomorphism to a full lattice in a real vector space. The height
in a chart with origin of height $o$ is $L(g)=o+H(g)$. Then
`heightMultiply` sends a Schwartz–Bruhat function $f$ to $(b\circ L)f$ for
any $b:\Lambda\to\mathbf C$. No decay condition on $b$ is needed.

For a point $\mu$ of `RealTorus` write $e_x(\mu)=\exp(i\mu(x))$, using a
representative of $\mu$. The character `heightCharacter` is $g\mapsto
e_{H(g)}(\mu)$. Let $D$ denote `BaseChange.twistedDistribution` for an
admissible complex representation $\rho$ and a linear operator $A$.
`imaginaryTrace` twists $\rho$ by this character and replaces $A$ by
$e_o(\mu)A$. Write $T(\mu)$ for the resulting trace on $f$.

The statement gives, for probability Haar measure on the torus,
$$
  \int e_{-y}(\mu) T(\mu)\,d\mu = D(1_{L=y} f).
$$
It also equates $T(\mu)=e_y(\mu)D(f)$ for every $\mu$ with
$D((b\circ L)f)=b(y)D(f)$ for every $b$. This identity concerns values of
the trace. Passing to support in the invariant quotient requires separation
by an appropriate family of traces. The calculation itself applies even
without an intertwining condition on $A$ or temperedness of $\rho$.
