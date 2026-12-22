# Rational diagram coordinates for a regular matching row

`DiagramMatchingRowStatement` states a derived step in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153. It
connects the diagram condition of §§2.5–2.6, pp. 124–126, to the set of
rational points and the connected centralizers used to count the pairs
$(y,X)$. The module does not prove this step.

Fix a regular row $j$ and write $\gamma$ for its image under the target
chart of `DiagramLevi`. The chart sends witnesses of the coefficient's
diagram predicate to rational diagrams. `DiagramRowModel` specifies the
converse at $\gamma$, coverage of matching rational classes by the
original source indices, invariance of the row locus by rational Levi
conjugation, and the meaning of the coefficient's neutral subgroup.
The latter is the group of rational points of the geometric torus part,
in the coordinates of `DiagramLeviModel`. Here `IsGeometricTorusPart`
uses divisibility and finite index in the geometric centralizer.
These requirements refer only to the original matching problem.

Assume the group bound on the Levi, the ambient unit position, this row
model and a `DiagramMatchingParameter` at $\gamma$. Write $T$ for the
hyperspecial twist of the unramified diagram, $\eta$ for its base and
$Z_0$ for the geometric Lie vector of the parameter. The conclusion gives
a rational Levi chart $\ell$ with the following `DiagramRowRealization`.

* Its group and twisted point maps agree with the specified inclusion
  on rational points. The whole locus is the image under $\ell$ of the
  Galois fixed points in the geometric orbit of $\exp(Z_0)\eta$.
* For every summand there is a rational point mapping to its representative,
  and the summand's connected subgroup is the image under $\ell$ of the
  rational points of its torus part.
* For every $y$ in $Y_\eta$ the image of $y\eta y^{-1}$ has prime-to-$p$
  order in the ambient realization. The rational points in the image of
  the geometric exponential on its domain map to topologically unipotent
  elements of the ambient group.

For the locus comparison, `DiagramLeviRealizationStatement` identifies
the rational chart with the full twisted coset. A row member is conjugate
to a summand, hence comes from a matching source point by covariance and
`UnramifiedCoefficient.value_ne_zero_iff`. Conversely a rational diagram
gives a matching source point. Move to an index by rational conjugation,
use covariance again and apply `LeviMatching.Presents` and invariance.
Now the parameter's locus identity applies. Its use does not require
choosing a rational point of the geometric orbit. The neutral comparison
follows by composing the two group maps at each summand.

The cocycle condition on $y$ places $(\sigma y)^{-1}y$ in $I_\eta$,
which centralizes $\eta$. Thus $y\eta y^{-1}$ is rational. Conjugating the
finite order coordinate of $\eta$ in the semidirect product and applying
`DiagramLeviRealizationStatement` gives the ambient order condition.
For the last assertion use `DiagramGeometricExpStatement` and continuity
of the map on rational points.
