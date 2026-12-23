# Comparison of Kummer cup products

Kaletha, *Global rigid inner forms*, §3.2, proves independence of the
choices of cocycle and roots in the definition of $\Theta_{E,S}$. Here
is a cochain argument for these two choices at fixed exponent $n$.
Write $p=\pi(\sigma)$ for the image of $\sigma$ in the finite quotient.
For two systems of roots $k,k'$ as in `KummerLift`, a `Change` consists
of $t:Q\to C$ with

$$
 k(p,q)^n t(pq)^n = t(p)^n\,{}^\sigma(t(q)^n)\, k'(p,q)^n.
$$

When the powered cocycles coincide one can take $t=1$. If they differ
by a coboundary with cochain $b:Q\to C$ and the power map is surjective,
`ofSurjective` takes $t$ to be a choice of roots of $b$.

The correction

$$
 u(\sigma,q) = \frac{k(p,q)t(pq)}{t(p)\,{}^\sigma t(q)\, k'(p,q)}
$$

has $n$th power one. The first argument can vary within a fiber of
$\pi$ because the roots $t(q)$ can move under the kernel. Expanding
and cancelling gives `correction_spec`, which says that the quotient
of the differentials of $k$ and $k'$ is the differential of $u$.
Contracting over the last variable, as in `CupPairing`, gives
`cochain_spec`. For the cup products $c,c'$ and the contracted
cochain $z(\sigma)=\prod_q L_{pq}(u(\sigma,q))$ this reads

$$
 c(\sigma,\tau)z(\sigma\tau)
 = z(\sigma)\,{}^\sigma z(\tau)c'(\sigma,\tau).
$$

The cochain $z$ is continuous if $\pi$ and the orbit maps on $C$ are
locally constant, since only finitely many values of $t$ occur.
