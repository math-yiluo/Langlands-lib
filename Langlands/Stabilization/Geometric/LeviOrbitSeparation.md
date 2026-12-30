# Separation of ordinary orbits in a regular stable Levi class

For a global Levi embedding $m:M\to G$ over a number field, let $W$ and
$Z$ be compatible central tori. In the setting of the regular stable sums
and induction of Arthur, *A stable trace formula I. General expansions*,
§1, pp. 16–22, (1.6)–(1.7), the ordinary orbits in one such sum can be
distinguished by their ambient images under a regularity condition. This
is a derived application of `LeviRegularConjugacyStatement` and
`LeviStableImageStatement`.

`LeviOrbitSeparationStatement` assumes both statements. It first considers
any finite set of places and tuples $x,y$ in the Levi related by geometric
conjugacy up to rational local central shifts. Assume the image of $x$ is
regular modulo $Z$, with a torus as its full local centralizer and trivial
geometric stabilizer of its conjugacy class under the central translations
at each place. If the two images lie in the same ordinary orbit modulo
$Z$, then the two source tuples lie in the same ordinary orbit modulo
$W$. Here `fullOrbit` permits all conjugators, without height conditions.

Now suppose the places include all archimedean ones. Let $\delta$ and
$\epsilon$ be regular stable classes for the Levi and ambient group,
respectively, each with its own character. Suppose one lift in $\delta$
maps to a lift in $\epsilon$. Then there is a unique **injection** from
the ordinary orbits in $\delta$ to those in $\epsilon$ carrying every lift
to its indicated orbit. Surjectivity would require a further argument.
