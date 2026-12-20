# Vanishing of maps from the unit on a finite field

Let $k$ be finite and let $\ell$ be a prime different from its
characteristic. For a bounded constructible Weil complex $K$ on
$\operatorname{Spec} k$, write $H^i$ for the geometric global sections
of its degree $i$ cohomology sheaf with their geometric Frobenius $F$.

`WeilPointVanishingStatement` assumes that $F$ has no nonzero fixed
vector on either $H^0$ or $H^{-1}$. Then every morphism from the constant
$\overline{\mathbf Q}_\ell$ in degree zero to $K$ vanishes in the derived
category of Weil sheaves.

This is a derived point calculation for the arithmetic splitting argument
in Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), Theorem 5.3.5 and Lemma 5.3.6, pp. 136–137. The two degrees come
from the length-one free resolution for an invertible action, as in
`CategoryTheory.Endofunctor.IsoAlgebra.exists_freeDerivedWeilResolution`.
The degree-zero condition rules out a nonzero underlying geometric map.
The condition in degree minus one addresses the possible kernel of
forgetting the Weil structure on derived morphisms.
