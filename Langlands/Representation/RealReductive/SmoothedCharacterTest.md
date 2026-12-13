# Smoothing a translated test on the full slice

This argument connects a weighted integral of a regular character to estimates
for coefficients, in the setting of Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorems 12.23 and 12.26(a), printed pp. 456
and 460–462. It uses the product formula from `SphericalFunctionProduct`.

Suppose the real reductive group has inner type, its zero group is the whole
group and its split Lie component is trivial. Write $K$ for the maximal
compact subgroup and $P=\int_K a(k)π(k)\,dk$ for the operator associated to a
continuous weight $a$ and probability Haar measure. Given a smooth compactly
supported test $f$, let $F$ be its weighted left average. The function
`smoothedTest` is

$$
 F_g(y)=\int_K a(k) F(g^{-1}k^{-1}y)\,dk.
$$

Both compact averages preserve the test space. Translation by $g$ acts on the
integrated operator by left multiplication by $π(g)$, by left invariance of
Haar measure. Applying the formula for integration of a compact average twice
gives $π(F_g)=Pπ(g)Pπ(f)$.

Fix $r\ge 0$. On the compact support of $F$, the continuous ratio $|F|/\Xi$
is bounded. When $z=g^{-1}k^{-1}y$ is in that support, $y=kgz$, so
$1+\sigma(y)\le D(1+\sigma(g))$ by compact translation control of Cartan
length. Thus

$$
 |F(z)|\le B(1+\sigma(g))^r (1+\sigma(y))^{-r}\Xi(y^{-1}kg),
$$

using inversion symmetry of $\Xi$. The same inequality holds off the support
since its left side vanishes there. Bounding $|a|$ by its supremum and
integrating over $k$ replaces the last factor by $\Xi(y)\Xi(g)$. This proves
`smoothedTest_bound`.

Finally assume $\Theta$ is a regular character representative with
$\int \Xi(y)(1+\sigma(y))^{-r}|\Theta(y)|\,dy<\infty$ in the extended
nonnegative reals. Apply the character identity to $F_g$ and integrate the
last bound against $|\Theta|$. This gives `smoothedTrace_bound`, namely

$$
 |\operatorname{tr}(Pπ(g)Pπ(f))|\le C_f\Xi(g)(1+\sigma(g))^r.
$$
