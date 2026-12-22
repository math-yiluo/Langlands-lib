# Splitting one orbital measure on tensor tests

`UnipotentMeasureSplittingStatement` compares two ways of expressing the
individual measure identities in the projection of unipotent coefficients.
It uses the normalization of Arthur, *A stable trace formula. I. General
expansions*, (1.4), pp. 18–19, the products and the adjoint restriction
in §2, pp. 29–33. The equivalences below are derived tests of compatibility.

Fix an identity part $p$ at $V$ and a finite family of unipotent lifts
$P$ there. For coefficients $a_x$ and a scalar $\rho$, put
$$
D(f)=\rho\sum_x a_x O_x(f),\qquad
D_j=\rho\sum_x a_x P.\mathrm{coord}((p,j),x).
$$
In an enlarged family at $S$, write $O_y$ for one orbital measure's
integral, $q_y$ for its basis ratio, $e$ for its original orbital label
and $k$ for its added class. Write $\sigma_k$ for the normalized orbital
integral on the added factor.

* **Ambient group.** Suppose $e$ is unipotent. For any added test $u$, the
  identity $D(f)=O_y(f\otimes u)$ for all $f$ is equivalent to
  $D_j=\mathbf 1_{e=(p,j)}q_y\sigma_k(u)$ for every $j$.
* **Proper Levi.** Let $I$ be the induction datum. Here $e$ belongs to the
  Levi, and the components of $I.\mathrm{ind}\Gamma(e)$ outside $p$ must
  vanish. Fix a scalar $R$ and an added test $t$ with $\sigma_k(t)\ne 0$.
  The identity
  $$
  D(f)\sigma_k(t)=R O_y(g\otimes t)
  $$
  for all $f$ and every corresponding constant term $g$ is equivalent to
  $D_j=I.\mathrm{res}\Gamma((p,j),e)q_y R$ for every $j$.

For the return relation, $a_x$ is one row of an induction matrix, $\rho$
is the corresponding raw unit integral and $R$ is the normalized weighted
unit integral for the proper Levi. The auxiliary test permits this last
integral to vanish. The equivalence makes no assertion of existence of
such a test, nor does it supply the raw splitting formula.
