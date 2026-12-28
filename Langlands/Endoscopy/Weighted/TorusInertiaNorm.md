# Coprime exponents on inertia coinvariants

This is an algebraic criterion for the compact torus comparison motivated
by Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146. The coprimality condition here is an additional condition on
the inertia action.

For an integral representation on \(X\), `coinvariantNorm` sums the action
over its finite faithful quotient. Translation permutes the summands, so
the sum factors through coinvariants. By `mk_norm` composing with the
quotient map is multiplication by the order \(h\) of this quotient.
Suppose positive integer multiplication on \(X\) is injective. Any element
of the coinvariants killed by \(n>0\) has zero norm, hence is also killed
by \(h\). If \(\gcd(n,h)=1\), the element vanishes. `nsmul_coinvariants`
also covers the infinite-index convention \(h=0\), in which case the
coprimality condition forces \(n=1\).

Consider equivariant integral maps in both directions between \(X\) and
\(Y\oplus Z\), with composites multiplication by \(n\) and all three
groups free of integer torsion. The return map is injective, so an inertia
element acting trivially on \(X\) acts trivially on both factors. Each
inertia image order therefore divides the index for \(X\). Under the
coprimality condition for \(X\), both induced maps on coinvariants are
injective because their composites are injective.

`ProductIsogeny.kernel_order` restricts these injections to the kernels of
\(\phi-q\), where the subgroup used for coinvariants is normal. For the
return map, applying the injective forward map reduces the verification to
the intertwining identity and multiplication by \(n\). The two embeddings
give equicardinality, and the kernel on the product is the product of the
two kernels. No assumption that inertia itself acts trivially is used.
