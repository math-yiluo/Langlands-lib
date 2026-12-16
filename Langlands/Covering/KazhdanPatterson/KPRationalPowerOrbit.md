# Rational power orbits in the adelic cover

`KPTraceCoverData.PowerOrbitVanishing` packages a vanishing distribution for a
family $x_i$ of rational Levi elements. The orbit representatives upstairs are
the rational lifts of the ambient matrices of $x_i^n$. The hypothesis supplies
nonzero measures on the centralizer quotients, with pushforwards finite on
compact sets, and asks that the sum of orbital integrals with coefficients
$d_i$ vanish for every compactly supported continuous anti-genuine function.

`PowerOrbitVanishing.eq_zero` proves $d_i=0$ for each $i$ if the block shape
has just one block, the Levi conjugacy classes of the powers are distinct,
$r>1$ and Mezo's Assumption 1 holds. The result applies to singular powers as
well. The measure conditions and the distribution identity remain hypotheses.

The proof constructs `KPGenuineOrbitFamily` for these lifts. Goodness follows
from `good_iff_pow`. Adelic conjugacy of rational matrices gives conjugacy over
a completion by evaluation at an infinite place and hence over the number
field by `kp_isConj_map_iff`. With one block the Levi embedding is surjective,
so conjugacy in the ambient group detects equality of the Levi classes.
For a compact set upstairs, project it to the adelic group and use conjugation
invariance of the characteristic polynomial. `finite_ambientSupport` then gives
only finitely many possible rational Levi classes of the powers. Finally
`KPGenuineOrbitFamily.eq_zero` applies in the adelic cover topology.
