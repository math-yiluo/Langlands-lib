# Compact averaging and Hilbert–Schmidt integration

`compactRightTranslatedWeight` takes a continuous map \(j:K\to G\) from a
compact space into a space with jointly continuous multiplication. It sends a
continuous compactly supported complex weight \(f\) and a point \(g\) to the
weight \(k\mapsto f(j(k)g)\). Continuity follows from continuity of \(f\) and
right multiplication, and compactness of \(K\) gives compact support.

`isHilbertSchmidt_integratedCompactSupportAction_of_compact_bound` takes a
jointly continuous action \(\sigma\) of a second countable topological group
\(G\) on a complex Hilbert space, a \(\sigma\)-finite left Haar measure \(\mu\)
on \(G\), and a continuous homomorphism \(j:K\to G\) from a compact topological
group. Both groups carry their Borel measurable structures. Suppose that on a
fixed Hilbert basis, every finite square sum of the compact operator integrated
against a continuous weight \(w\) is at most \(C\int_K |w|^2\,d\nu\), where
\(C\geq 0\) and \(\nu\) is Haar probability measure on \(K\). The theorem shows
that integration against any continuous compactly supported weight on \(G\)
gives a Hilbert–Schmidt operator.

Fix a finite set of basis vectors \(b_i\) and integrate the family
\((f(j(k)g)\sigma(j(k)g)b_i)_i\) in the corresponding finite Hilbert product.
This integrand is continuous and vanishes outside
\((j(K)\operatorname{tsupport} f)\times K\), a compact set. Integrating in
\(g\) first gives the family of images of \(b_i\) under the ambient integrated
operator, by left invariance of \(\mu\) and normalization of \(\nu\).
In the other order, the inner integral is the family of images of
\(\sigma(g)b_i\) under the compact operator with weight
`compactRightTranslatedWeight j hj f g`.

Parseval's identity and Bessel's inequality show that a uniform bound on the
finite square sums of an adjoint also bounds those of the original operator.
Applying the result to both adjoints bounds the square sums for \(AD\) by
\(\|D\|^2\) times the bound for \(A\). Apply this with \(D=\sigma(g)\), whose
operator norm is uniformly bounded on the compact set \(j(K)\operatorname{tsupport} f\).
The compact estimate and the supremum bound on \(f\) give a bound for the
norm of the inner integral, independent of the finite set of basis vectors.
The finite measure of the compact set then gives a uniform bound on the
ambient square sums. Nonnegative summability and Hilbert basis independence
give the basis witness in `IsHilbertSchmidt`.
