# Finiteness of elliptic parameters in a commuting family

`EllipticParametersStatement` gives a matrix criterion for the finiteness
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3 (3), pp. 61–62, used in vol. 2, VI.6.5, sum (3), p. 709.
The criterion concerns finiteness alone. The assertion of nonemptiness
in I.3.3 (3) is separate.

Let $D_i$ be endoscopic data for a common twisted matrix L-group and
cocycle class, with pairwise commuting semisimple elements $s_i$.
Then the endoscopic dual subgroups take only finitely many values.
For finiteness of the index set itself suppose further that

* each datum has a global realization `GlobalData`, in particular is
  elliptic, and its barred automorphism group has finite index count
  `barredAutOrder` different from zero,
* for each $i,j$ and $w\in W$ there is a lift in the L-subgroup of $D_i$
  whose matrix commutes with $s_j s_i^{-1}$,
* the $s_i$ are distinct modulo the fixed ambient centre `fixedG`.

These are the features of the fixed-centre parametrization used by
the criterion. For a fixed Levi datum the parameter varies by a
twist-fixed central factor, so the representatives commute. The
fixedness of the factors under the Levi Galois action lets one use
the Levi lifts in the second condition. Separation is imposed after
choosing representatives modulo the fixed ambient centre.

The first assertion comes from simultaneous eigenspaces in a faithful
matrix realization. In a fibre with given dual subgroup one compares
the ratios with the centralizer of the endoscopic L-subgroup in its
automorphism group. The two finite indices that enter are exactly the
barred centre and barred automorphism orders of VI.6.2.
