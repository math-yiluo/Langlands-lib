# Finite products of local classes

`SimilitudeFibreProduct` describes the part of an adelic fibre that meets a
given level outside a large finite set $R$. For every sufficiently large
$R$ and any lists of local representatives, the Cartesian product of the
index sets at $v\in R$ parametrizes these adelic classes without repetition.
The adelic points are in the norm-one group. They have the chosen components
in $R$ and coincide with a fixed reference elsewhere, including at infinity.
Outside $R$ the reference lies in the level and satisfies the twisted coset
condition there.

`SimilitudeFiniteFibreParametrization` asserts this property for the ordinary
stable fibre of a rational trace parameter and for the twisted fibre with
any chosen adelic point of stable norm that parameter. It assumes finite
matching and compatible archimedean charts.

The statement is derived from local detection of adelic conjugacy and the
uniqueness of the class meeting the level almost everywhere. At infinity,
definiteness and the cyclic chart force one class. This description allows
finite products to be used in summing over the contributing orbital integrals.
