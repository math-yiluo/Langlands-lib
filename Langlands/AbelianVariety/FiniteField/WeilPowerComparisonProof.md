# Comparison by the root of unity criterion

For an integral Weil number $x$ for $p^a$, evaluate the weight condition at
the given embedding $σ$. The identity $σ(x)\overline{σ(x)}=p^a$ pulls back
to $x\bar x=p^a$ in the CM field. Integrality also pulls back along $σ$ and
is preserved by complex conjugation. At a prime away from $p$ the product
has multiplicative valuation one, while each factor has valuation at most
one. Hence $x$ has valuation one there. This also applies to $y$ for $p^b$.

Set $z=x^b/y^a$. The denominator is nonzero by the corresponding product
identity. At primes above $p$ the hypothesis gives equality of the valuations
of numerator and denominator. Elsewhere both valuations are one. Thus $z$
belongs to the ring of integers by the valuation criterion for a Dedekind
domain. The product identities give $z\bar z=1$. Since CM conjugation
induces complex conjugation under every embedding, all complex conjugates of
$z$ have norm one. Kronecker’s theorem
(`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`) gives a positive $d$
with $z^d=1$, and clearing the denominator proves the equality.
