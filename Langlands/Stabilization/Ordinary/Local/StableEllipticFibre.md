# The stable kernel on elliptic tests at one fibre

In the central case of (3.5), Arthur, *A stable trace formula III*,
§3, pp. 34–36, uses membership in $\mathcal H^0$ (pp. 27–28) to kill
the evaluations at central translates of parabolic unipotent elements.
Results on cuspidal functions restrict the elliptic germ to stable
indices with $M'=M^*$, the case in which Arthur also imposes
instability. This kills the remaining evaluations.

`StableEllipticFibreStatement` studies the stronger test condition
of vanishing at every nonelliptic regular point together with
vanishing of the stable rows. It identifies the full annihilator
of these tests at one fibre in the source orbital quotient. This
is a local step towards deducing support from evaluations.

Let $U$ be a germ centre on the nonarchimedean source $X$ in
characteristic zero and fix a stable source $S$ on $X$. Write $V$
for the subspace of tests vanishing near the fibre, $E$ for
`X.elliptic` and $K$ for the kernel of the stable rows of $S$. Then

$$ V+(E\cap K)=(V+E)\cap(V+K). $$

If $X$ has coherent measures, `RowLaws` and a finite Levi cover, then
inside `U.distributions` the annihilator of $E\cap K$ is the sum
of `parabolicFibre` for that cover and `stableSourceOver` for $S$
over the semisimple fibre of $U$. The two summands may intersect.
This statement does not prescribe a basis of endoscopic distributions.
