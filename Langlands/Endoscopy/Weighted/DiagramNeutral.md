# Neutral roots and the first centralizer

`HasDiagramFirstRoots` is the description of $\Sigma_1$ at the end of
p. 27 in Waldspurger, *Endoscopie tordue sur un corps local* (2006
manuscript), §3.3. We use the [indivisible representative](DiagramRootOrbit.md)
$o$, write $\chi=N\alpha$ and set $x=s(N\check\alpha)$ and
$z=\chi(\epsilon)$. `DiagramRootOrbit.First` lists the possibilities
for a first centralizer root in that direction.

| Type | Multipliable restriction | $x$ | $z$ | Root |
|---|---|---|---|---|
| 1 | no | $1$ | $1$ | $\chi$ |
| 2 | yes | $1$ | $1$ | $2\chi$ |
| 2 | yes | $1$ | $-1$ | $2\chi$ |
| 3 | yes | $-1$ | $1$ | $\chi$ |

The last row uses the indivisible root underlying the type 3 root.
The two root norms agree by period halving, and the corresponding
coroot norms agree as on p. 28. The predicate specifies a set of roots.
It imposes no choice of a bijection between table entries and roots.

## Comparing the two centralizers

Call a centralizer root $j$ neutral if $s(g(\check j))=1$. The theorem
`DiagramFolding.neutral_iff` assumes the two descriptions of roots
`HasDiagramFirstRoots` and `HasDiagramCentralizerRoots`, the
[folding conditions](DiagramFolding.md), existence of norm characters
and the period relation for doubles. It proves that $j$ is neutral
exactly when it belongs to the image of `C.barredIndex`.

The relation `OnRay` means that the pullback of a character by
$\pi\circ g$ equals a positive integral multiple of $j$.
`first_onRay` evaluates the diagram's first root formula on fixed
cocharacters. Each term of the orbit sum has the same value, so the
multiplier is the period in the root table times its norm factor.
`ray_unique` uses the perfect pairing to turn two such expressions into
a linear dependence. Reducedness leaves equality or opposite roots.
Evaluating on a coroot excludes the opposite sign by positivity.

For `first_ray`, the $z=1$ cases give a single restricted root.
The dual value on its coroot is $x$ or, for a multipliable restriction,
$x^2$. Each is $1$ in the indicated cases. For $z=-1$, the doubled
root occurs and the dual value is $x=1$. Evaluation of the orbit sum
puts the first root on the corresponding ray in each case.
Conversely, `neutral_ray` starts with a root of the second centralizer.
If its ambient restriction has a half, the half is indivisible and
gives the negative sign row. Otherwise $z=1$, and either $x=1$ or
the restriction is multipliable with $x=-1$, since $x^2=1$ has just
these two solutions. The table supplies a first root on that ray.
Applying uniqueness in both directions gives the claimed image.
