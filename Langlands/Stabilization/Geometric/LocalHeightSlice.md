# Choosing local heights modulo the centre

In the local construction of J. Arthur, *A stable trace formula III. Proof
of the main theorems*, §3, p. 28 and pp. 32–33, ordinary orbital functions
have a prescribed central character, and almost compact tests have compact
support on each height fibre. The compact modifications (3.8) and (3.9)
use compactness modulo the centre. The following auxiliary constructions
relate the two notions of support to the class indices in `LocalOrbitChart`
and `LocalCentralEpsilon`.

## A slice of indices

Let \(D\) be a height chart on a topological group \(M\), with height
\(H\) and linear part \(L\). For a subgroup \(Z\) write
\[
 A(x)=\{H(zx):z\in Z\}=H(x)+L(Z).
\]
`centralHeightOrbit` is this set-valued function. It is locally constant,
since it depends only on the locally constant height. If \(H(zx)=H(x')\)
for some \(z\in Z\), then \(A(x)=A(x')\), by multiplication by \(z\)
and its inverse in the parameter of the translate. `selectedHeight` chooses
one height from each distinct set. Every set arising this way is nonempty.

For a quotient map \(\pi:M\to Y\) assume that points in the same fibre have
heights differing by an element of \(L(Z)\). Then `classHeight` on \(Y\)
is the descent of `selectedHeight` through \(\pi\), using
`LocallyConstantQuotient.descend`. The fibre hypothesis holds for the
projection onto \(M/Z\) when \(Z\) is normal, by `quotient_height_translate`.

For a family \(y_t\) in \(M\), `centralHeightSlice` retains exactly the
pairs \((z,t)\) with \(H(zy_t)\) equal to the chosen height for \(y_t\).
Every pair is a central translate of one in this set, by
`centralHeightSlice_covers`. The choice fixes a height and can leave
multiple indices at that height. On the slice, `centralHeightSlice_ht`
identifies the height in `centralOrbitChart` with `classHeight` at
\(\pi(y_t)\). These give the coverage, local constancy and height equalities
used by `centralEpsilon_construction`.

## A compact class support bound

Here the hypotheses on \(\pi\) are continuity and invariance under
\(x\mapsto z g x g^{-1}\) for \(z\in Z\), \(g\in M\). Suppose the closed
support of \(f\) is contained in \(ZC\) with \(C\) compact. Then
`bounded_weighted_orbitValues` takes \(K=\pi(C)\). For any lift \(a\)
with \(\pi(a)\notin K\), the integrand of
\[
 \int_{M_a\backslash M} w(q) f(z q^{-1} a q)\,d\mu(q)
\]
vanishes pointwise, as is seen on each representative of the coset. The
compact set is independent of the central translate, quotient measure and
complex weight on the quotient. This vanishing uses no convergence claim.
For the constant weight one, `bounded_centralCompactTests` obtains the
bound for every compact orbital class by taking a representative and using
`centralOrbitChart_almost`. The result applies to the ordinary quotient
integrals in the displayed form. It does not identify Arthur's supplementary
forms with such integrals or prove their full support theorem.
