# Changing the group and Lie coordinates of a measured orbital row

`Langlands.Endoscopy.Tempered.EquivariantRowStatement` is a change of
variables for the regular terms of a local character expansion. Its
application is to the transfer calculation of AGIKMS, Appendix D.4,
p. 189. The geometric slices and stabilizer masses can be computed on a
matrix realization and used on the original rational Lie algebra. The
statement is derived from equivariance and quotient integration.

Let $F$ be a nonarchimedean local field, $G,H$ topological groups with
Borel measurable structures, and $Y,Z$ topological $F$-modules with
the module topology and actions of $G,H$ respectively. All five types
are in `Type 0`. Suppose $b:G\to H$ is a topological group isomorphism
and $L:Y\to Z$ a continuous linear equivalence with $L(gy)=b(g)L(y)$.
Fix a measured orbital row $A$ on $Y$ with ambient measure $\mu$.

There are terms $T_j$ on $Z$ with ambient measure $b_*\mu$, indexed by
the same finite set. They have points $L(x_j)$, the same weights, and
unweighted orbital integrals given by testing the original terms against
$\phi\circ L$. They also have the following properties.

* Let $p:B\to B'$ be a homeomorphism preserving zero and carrying
  $db$ to $db'$ on Borel spaces in `Type 0`. If the stabilizer coordinate
  maps satisfy $b(e(Cv))=e'(C'(pv))$ for every $v$, then `FrameMass`
  with coefficient $m$ for $T_j$ in the primed coordinates implies
  `FrameMass` with coefficient $m$ for the original term.
* Suppose two character germs have the same dimension parameter, and
  each regular distribution on $Z$ is given by testing its counterpart
  on $Y$ against pullbacks by $L$. For every unit $s$, coefficient
  function $\Delta$ on the regular labels and replacement weights $w_j$,
  `RegularSlices` for the reweighted $T_j$ imply `RegularSlices` for
  the reweighted $A$ with the same $s$ and $\Delta$. The germ indices
  and regular labels agree on the two sides. There is no comparison
  hypothesis on lower distributions.
