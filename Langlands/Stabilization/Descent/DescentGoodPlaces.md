# Good places for the two actual covers

`DescentGoodPlacesStatement` states the comparison used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.5.9, p. 830, when applying VI.5.6, pp. 697–699.
It concerns the ordered triple of VII.5.2 (1), pp. 814–816, with
$\bar H_{\rm SC}$ first and $G'_{\epsilon,\rm SC}$ second.

## Domain and inputs

The occurrence is `y : K.Triple p` from VII.5.3, p. 817. Its child
already satisfies `GoodLevel`, including the root tests and intersection
with the prescribed levels. The parent and child pairs are normalized.
The supplied `T` and `R` are related by `R.Realized`. The equality
`R.raw = K.raw y.1 y.2.val` fixes the raw image of this child at this
representative. It holds by definition for `DescentGeometry.Site.row`
in [DescentRowAssembly](DescentRowAssembly.md). In a sum restricted to
`K.J`, use the underlying `K.Triple p` of the summand. No existence
of a summand or extra condition on the support of the sum is required.

The following data are hypotheses.

* `L : E.P.OutsideChanges E.R` gives the local charts with the level
  criterion and compatible local endoscopic changes. `OutsideComparison`
  specifies the transported change at `y.1` and the root and torus maps
  at omitted places as in [DescentRawInertia](DescentRawInertia.md).
  These comparisons concern the coordinate systems at the forgetful
  index, independently of the child parameter. They are additional
  geometric information beyond compatibility on stable classes.
* `AmbientPrime` applies the numerical condition of VI.1.1, p. 592, to
  the initial group. `Row.TorusInertia` asks that the original torus
  of the quasi-split frame have trivial inertia action on its character
  lattice, using the parent localization. This is the unramified torus
  input before descent, as in the inertia calculation of VII.1.7 (4),
  p. 765. Both conditions are at every finite place outside the given
  $V$. Neither asks for data on a descended cover.

## Origin of the conclusion

The raw inertia calculation of VII.5.2 (4), pp. 816–817, is isolated
in `DescentRawInertiaStatement`. With trivial raw Weyl value the
normalizer in `Realized.action` belongs to the torus by faithfulness
of the frame, so its conjugation on the torus is trivial. Ordinary
torus inertia fixes the ambient roots. The evaluation identity then
fixes the corrected ambient roots too. `gal_right` and `right_inj`
give trivial inertia on the signed indices of the second cover, and
`gal_match` transports this to the first. This is the hypothesis of
`DescentPinnedInertiaStatement` on each quasi-split simply connected
member. `DescentRowPrimesStatement` handles the ranks, Lie dimensions
and scales, including both orders of the crossed roots.

Thus the target is `Nonstandard.GoodPlaces T V` together with existence
of reductive models of the two completed groups at each omitted place.
The archimedean inclusion comes from the original `Input.arch`. This
file gives the statement only. It preserves $V$ and makes no change to
the tests, measures or multiplicities of a subsequent comparison.
