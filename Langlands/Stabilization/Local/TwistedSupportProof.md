# Translating finite orbital support into local duals

`Twisted.twistedSupport` proves the [two support comparisons](TwistedSupport.md)
for the supplied coordinates. Write $P$ for the invariant parameter and
$O_y$ for the semisimple elements of the fibre over $y$. For semisimple
$s$, membership in $O_y$ is exactly $P(s)\in\{y\}$.

The Jordan decomposition and constancy of $P$ on removing a commuting
unipotent factor identify $P^{-1}(\{y\})$ with the points over $O_y$.
The representatives for $O_y$ and for the unipotent classes in its
centralizers cover that fibre by finitely many rational orbits. Thus
`sourceOver_eq` identifies `sourceOver` for $O_y$ with the distributions
supported on the full fibre. Since the parameter space is Hausdorff
and zero-dimensional, `ClopenTests.supported_eq_sum` expresses this
space as the sum of the local duals indexed by the singleton $\{y\}$.
Rewriting the supremum over a subtype gives `Weighted.supportedOn`.

For the whole parameter space, `geom_eq_iSup` uses two facts. Invariance
of $P$ sends a finite collection of orbits into finitely many labels.
Conversely, `JordanParameter.finiteOrbits` gives the orbit bound above
each label, so each local dual lies in `sourceGeom`. The resulting
supremum over all labels is `Weighted.supportedOn` for the whole space.

Finally, rewriting the singleton spaces in the exceptional vanishing
condition with the first comparison gives the equivalence for `tests`
by `Epsilon.ExceptionalStatement`. This step uses the exceptional labels
directly and requires no separation of geometric conjugacy classes.
