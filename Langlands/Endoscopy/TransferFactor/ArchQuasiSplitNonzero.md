# Nonvanishing of the four-term product at infinity

For an admissible choice $c$ with strongly regular $\gamma_G$,
`Arch.deltaQuasiSplitPart_ne_zero` proves
$$\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}\ne 0.$$
These are the four terms of [the quasi-split product](ArchFactors.md)
other than $\Delta_{III_1}$. The argument applies to any absolute value
in the archimedean setting of [the relative statements](ArchRelativeStatements.md).
It adapts the [nonvanishing argument](QuasiSplitPartNonzero.md) for the
factors in Langlands and Shelstad, *On the definition of transfer factors*
(1987), §§3.3, 3.6–3.7.

The [centralizer bound for the image in $G$](ArchFirstComparisons.md)
and [the one for $\gamma_H$](ArchTorusComparison.md) put each centralizer
over the separable closure $K$ inside its torus. The choice already gives
maximality for $G$. For $H$, the conjugating isomorphism in `dualTorus_eq`
identifies the base change with a conjugate of the pinned maximal torus,
so `conjugatingIsoMaximalTorus` gives maximality over the ground field.

In both groups `root_ne_one` transports the centralizer bound to points
of the base change and chooses a root datum of its split maximal torus.
The lemma `characterValue_root_ne_one` then excludes the value one for
each root. The identification `characterValue_basePoints_symm_extend`
returns these inequalities in the coordinates used by the products.

Rationality and the root inequalities let `deltaII_ne_zero` exclude zero
arguments for the character factors. By `weylDiscriminant_ne_zero` both
discriminants are nonzero. Their quotient stays nonzero after raising it
to `placePower F` (one at a real place and two at a complex place) and
mapping to $\mathbb C$. The factors $\Delta_I$ and $\Delta_{III_2}$ are
complex units by construction.
