# Fine symmetry characters of a finite diagonal lift

Let $U$ be a finite diagonal lift of a root induction with endoscopic
Levi $(\rho,S)$ and original Levi $(\sigma,M)$. Write $\delta$ for the
lift's action, $C$ for its integral cocharacter coinvariants and $C^1$
for the kernel of `globalDegree` in $C$. Here the fine symmetry group
means this finite lattice quotient $C^1$.

`globalDuality` identifies the components of the complex dual torus
fixed by $\delta$ with the complex character group of $C^1$. It uses
`dualityOn` with `globalDegree_kernel`. Composing with passage to
components gives the surjective map `fineCharacter`. For a geometric
cocharacter $y$ killed by `leviDegree` of the original Levi, the character
of $\kappa$ takes `zeroProject` of $y$ to $\kappa(y)$. The equality test
`fineCharacter_eq_iff` follows from the component equality test because
`globalDegree` of $[y]$ equals the original Levi degree of $y$.

The fixed endoscopic centre lies in the fixed torus by `global_center`.
Restriction to this centre defines `fineCenter` and preserves the
same evaluation rule, in particular for every induction representative.
Its image consists exactly of characters trivial on `fineRelations S`,
the subgroup of $C^1$ cut out by the span of the projected $S$-coroots.
Indeed, a central character kills the generators, hence their span.
Conversely, lift a character of $C^1$ to a fixed dual point. Each
$S$-coroot projects into $C^1$ since $S\subseteq M$. Triviality on these
classes makes the lift central for $S$, and `global_center` identifies
that centre with the endoscopic one. All these assertions concern the
integral coinvariants and their complex characters.
