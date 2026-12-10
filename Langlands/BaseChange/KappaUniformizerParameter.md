# The uniformizer parameter of the determinant weight

Let \(F\) be a finite extension of \(\mathbb Q_p\), let \(\varpi\in F^\times\)
have normalized order one, and suppose the kernel of
\(\kappa:F^\times\to S^1\) consists of the elements of order divisible
by \(r>0\). The theorem `kappaUniformizerParameter` identifies the
complex-unit-valued character associated to \(\kappa\) with the
unramified character of parameter \(\zeta=\kappa(\varpi)\). It gives
\(|\zeta|=1\), multiplicative order \(r\) in \(\mathbb C^\times\), and
the primitive root property in \(\mathbb C\).

For \(a\in F^\times\), the element \(a\varpi^{-\operatorname{ord}(a)}\)
has order zero and lies in the kernel. This gives
\(\kappa(a)=\zeta^{\operatorname{ord}(a)}\). Applying the kernel
condition to each nonnegative power of \(\varpi\) determines the order
of \(\zeta\). For the unramified extension in Waldspurger's local
cyclic induction setting, `kappa_eq_one_iff_dvd_order` supplies the
kernel condition by the local norm calculation.

The construction `IsKappaIntertwiner.twistEquiv` uses the nonzero
operator on an irreducible representation to realize an equivalence
from the twist by \(\kappa\circ\det\) to the representation. The
kernel and image are invariant, so the operator is bijective.
Its covariance equation gives the intertwining identity in this
direction, as required for the determinant-weighted traces.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires*, Canadian Journal of Mathematics 43 (1991), 852–896,
§§II.1, III.1. [DOI](https://doi.org/10.4153/CJM-1991-049-5)
