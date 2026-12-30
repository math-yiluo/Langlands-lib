# Density from orbital values for locally closed orbits

`Langlands.HarmonicAnalysis.Distribution.OrbitDensityStatement` gives a
criterion for all covariant distributions to vanish on a space of tests.
Its proof `orbitDensity` develops the localization argument of
`TwistedDensityReduction` using `Distribution.orbitSeparation` on closed
invariant subspaces. This allows infinitely many orbits and does not require
a globally separating invariant map.

## Hypotheses and conclusion

Let $G$ be a locally compact, σ-compact nonarchimedean group acting continuously
on a second countable totally disconnected locally compact Hausdorff space $X$.
Assume all orbits are locally closed. Fix a locally constant character
$\omega:G\to\mathbb C^\times$. Write $g^*f(x)=f(gx)$. Let $R$ be a complex
subspace of the compactly supported locally constant tests containing every
relation $g^*f-\omega(g)f$.

For each $x$ such that the stabilizer character takes positive rational values,
assume there is a distribution $L$ killing $R$ with the following two properties.

* $L$ kills every test vanishing on $Gx$.
* The topological support of $L$ contains $x$.

Then every distribution $T$ satisfying $T(g^*f)=\omega(g)T(f)$ kills $R$.
The first property uses the pointwise annihilator `supportedOn` even when
$Gx$ is not closed. For unitary $\omega$, the stabilizer test just asks for
triviality there.

## Proof

Put $N=R\cap\ker T$. Both $R$ and $N$ contain all the relations. We show
$R\subseteq N$.

First suppose a continuous invariant map to a product of discrete two-point
spaces separates orbits. For $f\in R\setminus N$, algebraic duality supplies
a functional killing $N$ but detecting $f$. This functional is covariant
because it kills the relations. By `eq_zero_of_fiberwise`, it suffices to
show that all covariant functionals supported on a single fiber kill $f$.
Each fiber is closed and has at most one orbit. Apply `characterSpanning`
with the kernel of evaluation at $f$. The assumed distributions provide
the generators since they kill $R$, hence also the relations, and their
pointwise annihilator condition passes to the orbit closures. This proves
the inclusion in the separated case.

For the general case, consider the closed invariant subsets $C$ with the
property that every $f\in R$ vanishing on $C$ belongs to $N$. The whole
space has this property. For a nonempty chain, if $f$ vanishes on the
intersection, compactness of its support implies that it already vanishes
on some member of the chain. Zorn's lemma therefore gives a minimal $C$.

Suppose $C$ is nonempty. Its orbits are locally closed by preimage, so
`orbitSeparation` gives a nonempty relatively open invariant $V\subseteq C$
on which the separated case applies. Use closed restriction $r$ to $C$
and extension by zero $e$ from $V$ to $C$. Replace $R,N$ by
$e^{-1}(rR),e^{-1}(rN)$. They still contain all relations, by surjectivity
of $r$ and compatibility of both operations with pullback.

For a point of $V$ the stabilizer is unchanged. Its distribution $L$ descends
to $C$ because it kills all tests vanishing there. The descended distribution
kills $rR$ and its support contains the point, since the image of that support
is closed and supports $L$. Restriction to $V$ by composing with $e$ kills
$e^{-1}(rR)$ and preserves the pointwise orbit condition. It still sees the
point. Indeed the open complement in $V$ of the restricted support maps to
an open subset of $C$ on which the descended distribution vanishes, since
any test zero outside that subset is an extension by zero from $V$.

Thus $e^{-1}(rR)\subseteq e^{-1}(rN)$. For $f\in R$ vanishing on $C\setminus V$,
write $rf=e\psi$. The inclusion gives a $k\in N$ with $rk=rf$. Then $f-k$
is in $R$ and vanishes on $C$, so $f-k\in N$ and $f\in N$. Hence the strictly
smaller closed invariant set $C\setminus V$ has the defining property,
a contradiction. The minimal set is empty and the desired inclusion follows.
