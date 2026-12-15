# Twisted spaces of points

`Langlands.Endoscopy.TwistedSpace G X` records two commuting, simply transitive
$G$-actions on a nonempty set $X$. The types may lie in different universes.
The structure has no distinguished point. For each $p$, the bijectivity fields
express existence and uniqueness of a solution $g$ to $gp=q$ and to $pg=q$,
respectively, for every $q$.

## Coordinates

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), I.1.1, printed pp. 2–3, especially the
paragraph defining the twisted space on p. 3. The registered PDF
`moeglin-waldspurger-2016-twisted-stabilization-1` has SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
MW work with a connected reductive group and an algebraic variety over a
field of characteristic zero. Here we extract the group and set of points,
requiring nonemptiness on the points under consideration. The definition
makes no assertion of representability, Galois descent or existence of
rational points.

For a chosen $δ$, `chart δ` sends $a$ to $aδ$, while `rightChart δ` sends
$g$ to $δg$. Composing the latter with the inverse of the former defines
`ad δ`. It is bijective by construction. For multiplicativity, move $y$
past $δ$ in $(\operatorname{ad}_δ(x)δ)y$ using commutation of the actions,
then use injectivity of the chart. Thus $δg=\operatorname{ad}_δ(g)δ$ requires
no separate automorphism field.

`IsTopological` adds continuity of both actions and openness of their orbit
maps. Hence the orbit maps are homeomorphisms, giving `chartHomeomorph`
and the continuous group automorphism `continuousAd`. `ofAut θ` is the
coordinate model $Gθ$ on $G$ with actions $a p$ and $p\,θ(g)$.
`ofAut_isTopological` uses the homeomorphisms of left and right translation
and the supplied topological automorphism.

## Integration

The following definitions express the unweighted convention of
`Langlands.TraceFormula.TwistedOrbital` intrinsically. `conj x p` is
$x^{-1}p x$, so `conj_mul` gives a right action. `IsConjugate H` uses
conjugating elements in $H$. `centralizer p` is the full stabilizer in
$G$, corresponding to MW's $Z_G(p)$, which MW distinguish from its
algebraic identity component $G_p$.

For $c$ in the stabilizer, conjugation by $cx$ has the same value at $p$
as conjugation by $x$. Hence `orbitFunction p f` descends by
`QuotientIntegration.descend` to the actual cosets $Z_G(p)x$ in
`LeftQuotient`. `orbitalIntegral p ν f` is
$$\int_{Z_G(p)\backslash G} f(x^{-1}p x)\,dν(x).$$
It uses $ω=1$, with no discriminant or component factor. As in
`TraceFormula.twistedOrbitalIntegral`, this is a total Bochner integral
for a supplied quotient measure, zero by convention on nonintegrable
functions. To use it with the quotient normalization, one supplies
`QuotientIntegration.IsCompatible` for the ambient, centralizer and quotient
measures. This requires the Weil integral formula and integrability of
averages for continuous compactly supported functions, nonzero regular
quotient measure and right invariance. Convergence of an individual orbital
integral is a separate `Integrable` condition on `orbitFunction`.
