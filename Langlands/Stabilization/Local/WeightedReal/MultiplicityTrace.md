# Uniform bounds from compact multiplicities

`MultiplicityTraceStatement` fixes a real reductive group with maximal compact subgroup
$K$ and a Haar measure on $G$. Consider a unitary Hilbert representation $\pi$ in
which each continuous irreducible complex $K$-type of dimension $d$ has finite
multiplicity at most $Cd$. Write $C_+=\max(C,0)$.

* For each continuous compactly supported test $f$ there is a nonnegative $B_f$
  independent of the representation and of $C$. For every finite subset $s$ of the
  index set of any Hilbert basis $b$ as in the statement,
  $$\sum_{i\in s}\|T b_i\|^2\le C_+ B_f$$
  holds for both $T=\pi(f)$ and $T=\pi(f)^*$.
* For each smooth compactly supported test $f$ there is a nonnegative $B_f$, again
  independent of the representation and of $C$, such that $\pi(f)$ is trace class and
  $$|\operatorname{tr}(A\pi(f))|\le \|A\| C_+ B_f$$
  for every bounded complex linear endomorphism $A$ of its Hilbert space.

This is a derived estimate for the spectral bounds in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471,
especially (2). Compact averaging controls square sums by multiplicity. Factoring
smooth tests into sums of convolutions then allows two square-root bounds to give
linear dependence on $C_+$. An application to weighted characters still requires
control of the bounded operator paired with the integrated test and of the
multiplicities in the spectral family.
