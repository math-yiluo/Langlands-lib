# Continuous representatives of local extension classes

Kaletha, *Global rigid inner forms*, §3.5, uses a two-cocycle representing
each local extension class in the construction of the adelic class. The
following construction works for any `UExtension` of a Galois group
$\Gamma$ by the local band $u$. It does not require a local invariant.

`LocalSection` consists of a continuous section $s$ of the projection
$W\to\Gamma$ with $s(1)=1$. To construct one, use
`ProfiniteCohomology.exists_continuous_section` for the quotient of $W$
by the kernel. The induced bijection from the quotient to $\Gamma$ is a
homeomorphism by compactness and the Hausdorff property. Composing with
its inverse gives a normalized section.

For the inclusion $i:u\to W$, `LocalSection.factorSet` is characterized by

$$
 i(c_s(\sigma,\tau)) = s(\sigma)s(\tau)s(\sigma\tau)^{-1}.
$$

It is continuous because it is the $u$-coordinate of $s(\sigma)s(\tau)$
relative to $s$, using `Transgression.continuous_coord`. Associativity
and the conjugation action on $u$ give the cocycle identity. The
normalization follows from $s(1)=1$.

For a second section $t$, `change` is the continuous coordinate $b$ of
$s$ relative to $t$. Computing the coordinate of $s(\sigma)s(\tau)$ in
two ways gives `change_spec`,

$$
  c_s(\sigma,\tau)b(\sigma\tau)
  = b(\sigma)\,{}^\sigma b(\tau)c_t(\sigma,\tau).
$$
