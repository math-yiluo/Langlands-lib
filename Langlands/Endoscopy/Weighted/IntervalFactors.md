# Scalar factors on the smaller center

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.7 (9)–(11), pp. 202–203, compares coefficients under restriction
of the center. Here the operation of grouping the source vectors in (11)
is expressed in integral coordinates for an invariant cut. It suffices to
apply the geometric comparison at the upper endpoint of an interval.

Let $p$ be projection to $V_L^\perp$, where $V_L$ is the relative space
of $L$. For a character $j$ of the smaller center, `fiberFactors` is
$$
  c_L(j)=\sum_{i:\,\chi_i|_L=j} c_i
$$
over the whole original list with multiplicity. Write $x_i$ for the
original vector and $y_j$ for the vector of $j$. The projection formula
in `FixedRootRestriction` gives $p(x_i)=y_j$ in this fiber.

Suppose $L\le R$ and $j$ occurs as a restriction of some root in $R$.
Then $y_j\in V_R$ because projection removes a vector in
$V_L\subseteq V_R$. For any source index in the fiber, adding back
the removed component gives $x_i\in V_R$. Thus the inclusion of the
fiber indexed inside $R$ into the full fiber is a bijection.
`fiberFactors_eq` compares the scalar sums by this bijection and
`fiberFactors_smul` gives
$$
  c_L(j)y_j=\sum_{i\text{ in }R:\,\chi_i|_L=j}p(c_i x_i).
$$

For $L\le R\le H$, assume `TwistedRootRestrictionStatement` and the
centralizer data for $H$ with factors $d(j)$. Every restriction appearing
in $R$ occurs in $H$. Applying the displayed formula first at $H$ and
then at $R$ shows that $d(j)y_j$ gives the same projected sum at $R$.
This is `factors_of_upper`. It only identifies the weighted vectors. At
a zero direction there is no assertion that $d(j)=c_L(j)$.
