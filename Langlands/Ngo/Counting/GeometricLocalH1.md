# Local torus cohomology and geometric Picard twists

`GeometricLocalH1Statement` gives a pointwise form of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§8.2.2–8.2.3 and Lemma 8.2.4,
printed p. 143. It treats a torus \(T\) over \(F=k((t))\) for \(k\)
finite and a smooth integral model \(M\) of \(T\) with geometrically
connected fibres. This includes the local calculation needed when the
generic centralizer is a torus. The comparison uses only the generic
identification of the model with \(T\).

Fix an algebraic closure \(K\) of \(k\). The statement identifies the
completed maximal unramified field with \(E=K((t))\) over \(F\), preserving
and reflecting integrality. The power series disc is identified with the
spectrum of the valuation ring compatibly with the generic maps. For each
lift of geometric Frobenius, the field comparison carries its completed
action to geometric Frobenius on the coefficients of \(E\).

`GeometricLocalH1At` uses these choices for every \(T\) and \(M\) as
above. Write \(P\) for the geometric group of framed twists of the model
on the power series disc. The automorphism \(s\) of \(P\) applies the
specified coefficient automorphism to representatives on the punctured
disc. The local cocycles become coboundaries on inertia.

`IdentifiesLocalH1` gives a Galois action on \(P\) with locally constant
orbits, taking geometric Frobenius to \(s\). It uses the absolute Galois
group of \(k\) formed with `AlgebraicClosure k`. The resulting comparison
of locally constant cocycle classes is
\[
 H^1(F,T) \;\simeq\; H^1(k,P).
\]
It is characterized as follows. Evaluate the residue-field cocycle at
geometric Frobenius and take its class in the torsion of
\(P/\{p\,s(p)^{-1}\}\). On the local side, write the restriction of a
cocycle \(z\) to inertia as \(b\,i(b)^{-1}\). For the fixed lift \(f\),
take \(b^{-1}z(f)f(b)\), extend the resulting inertia-invariant point
to the completed unramified field, and take its framed twist in Laurent
coordinates. Its class must be the same. For the action and evaluation
in the statement there is a unique isomorphism satisfying this condition.

This formulation uses the group of geometric twists and its discrete
coefficient cohomology. It makes no representability assertion about the
Picard functor.
