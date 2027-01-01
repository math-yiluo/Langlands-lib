# Localization of the ordinary stable-class injection

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.4, p. 757, give the commutative square for rational
semisimple classes and stable parameters. `ParameterRestrictionsStatement`
expresses this square with the global injection installed by `withClasses`
and local injections supplied in geometric coordinates. This adds the
class comparison to the parameter restriction of `ParameterChanges`.

## Input at a completion

`LocalEvaluation` specifies the local representative formula of VII.1.2,
pp. 751–756, used over a field of characteristic zero as in VII.1.4. It
identifies the local parameter points and Weyl group with the coinvariant
torus and its Weyl group in a quasi-split chart. A normalizer element
in the connected centralizer must act through the subgroup `central` at
the given parameter point. For each local semisimple point and each
transporter taking it into the torus, `evaluate` requires a pair in the
class assigned by the local injection. Its torus point is represented by
the transported point and its Weyl values have lifts differing on the
left from the translated cochain by elements of the connected centralizer.
This condition allows an unnormalized pair. It refers only to local data.

`CommonPlace` records the compatibility of the two charts for a given
restriction. Its Galois homomorphism must be the one from the chosen
localization. An injective homomorphism on geometric points intertwines
the Galois actions and twists, takes the global inner cochain to the
local one, and respects the chart maps on diagonal points. The torus map
commutes with inclusion and conorm in the prescribed coordinates.
Normalizer lifts must induce the indicated Weyl map, and connected
centralizer elements must stay in the connected centralizer. Construction
of these geometric data and of the local injection is external to the
comparison.

## The three conclusions

* For every global semisimple point $a$ there is a local semisimple point
  $b$ with coordinates equal to those of $a$ at $v$, and
  $\chi_v([b])=r_v(\chi_{\rm desc}([a]))$. Indeed, comparing the two
  sets of lifts at the extended transporter gives left corrections in the
  local connected Weyl subgroup, the equivalence of VII.1.1 (3), p. 750.
  The assertion includes archimedean places and uses no ellipticity test.
* Given these data at the places in $V$, the localization of a global
  rational conjugacy class belongs to `rationalClasses O` exactly when
  its parameter label belongs to `fibre O`. This is the equality of
  indexing sets used in VII.1.12 (i), pp. 772–773. It is the second
  conjunct of `RationalLocalization`. The separate coefficient summation
  in the first conjunct is outside this statement.
* Given the data at the omitted finite places for an `Outside` system,
  `RationalPlaces` holds. This concerns local images of rational points,
  without asserting that every global parameter has such a point.
