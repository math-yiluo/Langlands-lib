# Detecting torsion at the point of a torus complex

`PairingPointStatement` gives a sufficient condition for the inverse
pairing of a [relative transfer factor](../SimultaneousTransfer/Bifactor.md)
to have absolute value one. It derives the condition from the cycle and
boundary laws of [TorusComplex](../Principal/TorusComplex.md).

Write a cycle for the complex $d:A\to B$ as $x=(a,b)$, with $a$ a
multiplicative cocycle on $\Gamma$ and $d(a(g))=b^{-1}g(b)$.
`FinitePointLift` means that for some $k>0$ and $u\in A$ we have
$b^k=d(u)$ and the map
$$
g\longmapsto a(g)^k/(u^{-1}g(u))
$$
has finite range. This condition is equivalent
to $x^n$ being a total boundary for some $n>0$. The reason is that the
corrected cocycle takes values in $\ker d$, and multiplication over its
finite range provides a cochain trivializing a positive power. If $a$
has finite range and every $\Gamma$-orbit in $A$ is finite, it suffices
and is necessary that a positive power of $b$ lie in the image of $d$.

`RegularPointLift` adds the condition that the first cochain of every
natural power of $x$, including power zero, satisfies the regularity
predicate of the complex. This predicate is arbitrary in `TorusComplex`.
If either the geometric cycle or the dual cycle of a `PairingTerm`
satisfies `RegularPointLift`, then the inverse pairing $\Delta_{\rm imp}$
has finite order and complex norm one. This uses bilinearity and
invariance under boundaries only on cycles. The statement gives a
criterion and does not assert that a particular point or its powers lift.
