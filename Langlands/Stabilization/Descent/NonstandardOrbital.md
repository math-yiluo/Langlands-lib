# Local nonstandard correspondence in the discriminant normalization

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6, p. 698, define matching by comparing the normalized
stable orbital integrals. `LocalPin` uses the completion at any place of
a number field with a pinning over its algebraic closure. `tests` consists
of compactly supported complex functions on the Lie algebra. At finite
places they are locally constant. At infinity we impose smoothness on all
real plots whose linear coordinates are smooth in the chosen embedding
of the completion into the complex numbers.

For a fixed ambient Haar measure and a rational representative $Y$,
`Orbit.value` integrates $f(\operatorname{Ad}(g^{-1})Y)$ against the
quotient measure on $G_Y(F_v)\backslash G(F_v)$. The multiplier is
\[
\left|\det(\operatorname{ad}Y\mid\mathfrak g/\mathfrak g_Y)\right|_v^{1/2}.
\]
`modulus` uses the residue-normalized absolute value at finite places and
the norm raised to the local multiplicity at infinity. `Orbit.form`
uses integrability to make this a linear form. `Family` lists the rational
orbits in the stable class exactly once and `Family.form` adds their forms.

`Row` uses the same regular toral parameter and its image under the
triple's Lie map. For each pair of representatives it imposes
`LeviTriple.IdentifiesCentralizers` and pushforward of additive Haar
measures. `ExponentialMeasures` fixes Haar measure on each stabilizer by
comparison near zero. `IsCompatible` imposes the quotient integral formula.
`Data` assumes these rows exist for corresponding regular pairs, cover
both regular stable loci and give convergent integrals. `Matches` tests
all such rows, with each ambient Haar line in its fixed coordinate.

`NonstandardOrbitalStatement` isolates the quotient argument of (4).
It equates existence of matching tests in both directions with existence
of a unique linear equivalence of the two joint orbital quotients whose
graph is matching. Given this equivalence, pullback identifies two linear
functionals exactly when they agree on matching tests. The analytic
existence of transfer and the restriction to nilpotent support in (5)
remain separate questions.
