# Comparing two lifts in the quotient by twisted conjugation

The module proves `TwistedPushStatement` as `twistedPush`, at the universe levels of the statement. Write $q_a(x)=a\,x\,\theta(a)^{-1}$ for the twisted conjugation `twistedTranslation θ a`, and $\int t$ for the Haar mass `Distribution.ofMeasure μ t`.

## Three auxiliary identities

`integral_twist` shows that $q_a$ preserves integrals for $\mu$: it is a left translation by $a$ followed by a right translation by $\theta(a)^{-1}$, and $\mu$ is both left and right invariant.

`equivariant` shows, for every $a\in G$,
$$ P(u(a\,\cdot),b)=P(u,b)\circ q_a . $$
Both sides are tests on $G$, so by injectivity of the test density map (`RenardUniformDensity.testDensity_injective`) it suffices to compare their integrals against every test $k$. On the right, the substitution of `integral_twist` replaces $k$ by $k'=k\circ q_{a^{-1}}$ and leaves $P(u,b)$. Both sides are then expanded by the defining identity `IsTwistedPush`. After the substitution $g\mapsto ag$ in the outer integral of the right side, the two integrands agree, since
$$ q_{a^{-1}}\bigl(ag\,\iota(m)\,\theta(ag)^{-1}\bigr)=g\,\iota(m)\,\theta(g)^{-1}. $$

`conjugate` shows, for every $h\in H$,
$$ P(u,b(h\,\cdot\,h^{-1}))=P(u(\cdot\,\iota(h)),b). $$
Again the two sides are compared against every test $k$. The outer integral is changed by the right translation $g\mapsto g\,\iota(h)$, and the inner integral by the conjugation $m\mapsto h m h^{-1}$, which preserves $\nu$ by left and right invariance. The indicator of $V$ is unchanged because $V$ is conjugation invariant, and
$$ g\,\iota(h)\,\iota(m)\,\theta(g\,\iota(h))^{-1}=g\,\iota(hmh^{-1})\,\theta(g)^{-1} $$
because $\theta$ fixes $\iota(h)$.

## The comparison

Suppose $P(u,b)-d f$ is not in the submodule `twistedDifferences μ θ`. Then `Submodule.exists_le_ker_of_notMem` gives a linear functional $D$ on tests on $G$ whose kernel contains this submodule and with $D(P(u,b)-d f)\neq 0$. Since each $q_a$ is a homeomorphism preserving $\mu$, every difference $t\circ q_a-t$ is a generator of the submodule, so $D(t\circ q_a)=D(t)$ for all $a$ and $t$.

Put $E(w)=D(P(u,w))$, a distribution on $H$. For a fixed test $w$ on $H$, the functional $t\mapsto D(P(t,w))$ is left invariant by `equivariant` and the invariance of $D$. The uniqueness of left-invariant distributions in `RenardHaar.measureHaarBridge` makes it a multiple of $t\mapsto\int t$, and evaluating at $u$, which has mass one, identifies the multiple:
$$ D(P(t,w))=\Bigl(\int t\Bigr)\,E(w). $$
The distribution $E$ is conjugation invariant: by `conjugate` and this formula, $E(w(h\,\cdot\,h^{-1}))=\bigl(\int u(\cdot\,\iota(h))\bigr)E(w)$, and right invariance of $\mu$ makes the mass equal to one.

Apply the formula at $(v,b')$. The hypothesis $P(v,b')=f\circ q_a$ and the invariance of $D$ give $D(f)=(\int v)\,E(b')$, and the hypothesis on $b'$ applied to $E$ gives $E(b')=E(b)$. Hence
$$ D(P(u,b)-d f)=E(b)-d\Bigl(\int v\Bigr)E(b)=0 $$
since $d\int v=1$, a contradiction.
