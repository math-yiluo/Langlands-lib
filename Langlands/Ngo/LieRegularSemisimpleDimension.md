# Regular semisimple vectors are regular

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §1.4, pp. 12–13, observes that the regular semisimple open
of $\mathfrak g$ lies in the regular open. This module proves the first
assertion of `LieRegularSemisimpleStatement` from two hypotheses about a
split pinned group $G$ over a field $k$.

* `hrep` identifies the base change of the maximal torus over every
  algebraically closed extension $K$ as a representative of the centralizer
  of a toral vector at which the root discriminant is invertible.
* `horbit` is the second assertion of `LieRegularSemisimpleStatement`.
  Each regular semisimple geometric fibre is covered on geometric points
  by the adjoint orbit of such a toral vector.

The result is `RegularSemisimple.regularity`. Its hypotheses
`GoodCharacteristic` and `IsCharacteristicMap` are not used in the proof.
They are kept so that its signature matches the target statement.

## Proof

In `topologicalKrullDim_torus_baseChange` the split torus is smooth and
connected, so `smoothConnectedRelativeDimension` gives a relative dimension
$r$. By `Lie.dimension_eq_of_smoothOfRelativeDimension` and
`IsSplitTorus.finrank_characterLattice_eq_lieDimension`, $r$ is the rank of
the character lattice. Smoothness of relative dimension $r$ is stable under
base change to $K$. The base-changed torus is nonempty, since it has a unit
section. So `ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension`
gives topological dimension $r$.

`topologicalKrullDim_fibreGroup_toralVector` uses `Lie.adjointElementStabilizer`
to show that the stabilizer `fibreGroup b x` of the $K$-point $x$ of the toral vector
represents the same centralizer subgroup functor as the base-changed torus.
`IsRepresentedBy.isoOfIsRepresentedBy` gives an isomorphism of group schemes,
hence a homeomorphism of underlying spaces. The dimension therefore equals
that of the torus.

`topologicalKrullDim_fibreGroup_adjoint` uses `fibreTransport` to identify
the stabilizers of $v$ and $\mathrm{Ad}(g)v$. The vector
scheme is affine and hence separated, which `fibreTransport` requires.

In `regularity` the regular semisimple locus is open. To prove that it
lies in the interior of `lieRegularSet`, it suffices to show that every
point $s$ of this locus belongs to `lieRegularSet`.
Let $K$ be an algebraic closure of $\kappa(s)$, and let $x$ be the geometric
point $\operatorname{Spec} K \to \operatorname{Spec}\kappa(s) \to \mathfrak g$,
viewed as a $K$-point over $k$. `fibreDimension` identifies the dimension of
the fibre of the stabilizer at $s$ with that of `fibreGroup b x`. Write $c$
for the characteristic of $x$. Since $\operatorname{Spec} K$ is a single point
mapping into the regular semisimple open, `regularSemisimple_iff_unit` makes
$c(\mathfrak D)$ a unit. `horbit` then gives a toral vector with
coordinates $z$ lifting $c$, together with $a$ conjugating it to $x$. Its
discriminant $z(\mathfrak D)=c(\mathfrak D)$ is a unit, so `hrep` applies.
The two lemmas above then give dimension equal to the rank.
