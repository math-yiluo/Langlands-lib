# The equation on regular parameters

For a nonstandard Levi pair $M$ with common action $\rho$, let
$j$ be an equivalence of the rational regular parameter spaces
over the same local field with the same unramified quotient $\pi$.
For complex functions $S,T$ on these spaces,
`PairedRegularIdentity M π j S T` means
$$
 S(b) = c T(j(b)) \qquad\text{for every rational regular } b.
$$
Here $c$ is `ρ.coefficient M`. It divides the full relative index
by the Levi relative index, with the second fixed coroot lattice
first and the transported first lattice second in both indices.

This isolates the equation in Waldspurger §3.7 with the corrected
factor. An application to the stable integrals must also establish
`MapsRegularParameters M π h j`, supply the stable values of the
unit functions with the compatible measures, and check the hypotheses
of the comparison. None of these conditions is inferred merely from
equality of two complex functions.

Two consequences follow directly from the equation.

* `iff_integral` reduces it to integral regular parameters when $j$
  preserves and reflects integrality and the two functions vanish off
  the integral loci. At every omitted parameter both values are zero.
* `scale_iff` multiplies the values at $b$ and $j(b)$ by the same
  arbitrary nonzero scalar $a(b)$. The inverse equivalence defines the
  factor at every second parameter. Cancellation gives the equivalence
  with the original equation.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §3.7, pp. 139–141. `waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
* J.-L. Waldspurger, *Errata*, 3 November 2009, §1, p. 1. `waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`.
* C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Remark 17.7, Notation 17.8 and Theorem 17.9, pp. 173–174. `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
