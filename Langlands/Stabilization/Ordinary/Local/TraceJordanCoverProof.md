# The orbit count from rational Jordan decomposition

Apply `exists_rational_jordan` over the completion. Its semisimplicity condition after extension to the algebraic closure implies `Component.Semisimple` by testing on the extended representations and using `RealCompactForm.rationalMatrix_baseChange_extend`. Its unipotence condition is the one in `Component.HasSemisimplePart`.

For a point $x$ over $t$, let $y$ be its semisimple part. By `orbitalTraceParameter` we have $\pi(y)=t$. Choose $a\in S(t)$ with $y=z g^{-1}ag$ for a central image element $z$. The conjugation law for `HasSemisimplePart` gives $gxg^{-1}=zau$ with $u$ unipotent and commuting with $za$. Cancelling $z$ shows that $u$ commutes with $a$. Thus $u=h^{-1}bh$ with $b\in U(a)$ and $h$ centralizing $a$. Substitution gives
$$
 x=z(hg)^{-1}(ab)(hg).
$$
Take the union of the images of $U(a)$ by left multiplication by $a$ over the two finite lists. Apply the cardinality bound for finite unions twice and the bound for an image once.
