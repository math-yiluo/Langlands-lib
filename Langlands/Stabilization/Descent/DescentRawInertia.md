# Inertia at an admissible summand

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.5.2 (4), pp. 816–817, invokes the calculation of
VII.1.7 (4), p. 765. `DescentRawInertiaStatement` is a derived form of
that calculation on the actual pairs of VII.5.3, p. 817. It separates
four Weyl values before any passage to stable classes. This module states
the comparison and gives no proof.

## Data of the comparison

* `RootRestriction U v` identifies the absolute root indices of one
  global parameter chart with those of its localization. It respects the
  presentations of the torus parameters, the reflections and type three.
  The norm value on a transported torus point is its image under the
  embedding of algebraic closures of `U`'s input, written on fields via
  `Spec.preimage`. These are geometric data of restriction as in
  VII.1.4, p. 757. The first assertion says that membership in the
  connected Weyl subgroup is reflected as well as preserved. Indeed
  `Coordinates.generated` tests the norm against $1$ or $-1$ according
  to the type. The field embedding reflects these equations. The
  generators therefore correspond under the injective Weyl map.
* `L : E.P.OutsideChanges E.R` includes the level criterion of VII.1.6,
  p. 761, trivial inertia on the local ambient Weyl groups and the
  unramified local endoscopic shift of VII.1.7. `NormSquare` concerns
  the underlying torus parameters. For a family index, the two vertical
  restrictions use the same Galois homomorphism, the parent restriction
  on torus parameters is injective and the two routes around the square
  agree up to one local parent Weyl element for all points. For the extra
  inner index `original` is the identity, so this comparison is empty.
* `Transported K t` requires the raw map at the chosen representative
  to come from a `Transport` of the original change. This holds directly
  for `install K w r` at every representative. A comparison only in
  `Stab` could lose a factor from the connected Weyl subgroup.
* The action `E.C.act` is required to be faithful. For a row this follows
  from `Row.source` since `Model.coords` uses a subgroup of automorphisms
  of the torus parameter group.

## Why the four values are trivial

At a finite place outside the same $V$, take the restriction $\gamma$
of an element of local inertia. The chosen `y : K.Triple p` includes
both positive normalization and `GoodLevel` for its child. The criterion
and the representative comparison of `LevelComparisonStatement` give
membership in the local connected Weyl subgroup. Reflecting membership
gives the global test at the child. A normalized value in that subgroup
is trivial by the simple transitivity in `Chambers.adjust`.

For the shift, write $f$ for the global change and $r$ for the parent
restriction. The local change commutes with inertia on torus parameters
since its shift is trivial. The Weyl element in `NormSquare` also commutes
with inertia. Thus $r_T f_T$ commutes with inertia on child points.
Injectivity of $r_T$, the equation `f.galAct`, surjectivity of $f_T$ and
faithfulness on the parent torus force $f.\mathrm{shift}(\gamma)=1$.
This argument only uses torus compatibility at the omitted place.

Finally `Change.twist` for the parent restriction and injectivity on
Weyl groups give trivial inertia on the global parent Weyl group.
Transport by the chosen representative therefore preserves the trivial
raw value. The adjustment to `p` again lies in the connected Weyl
subgroup and positive normalization forces it to be trivial. All these
assertions refer to the same `y`. The chart comparisons are hypotheses
on the underlying data, independent of the two descended covers.
