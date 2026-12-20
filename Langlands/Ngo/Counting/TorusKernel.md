# Lang map and rational order for a one-dimensional torus kernel

Let \(k\) be a finite field with \(q\) elements. In the count of
Example 8.1.15 in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
pp. 141–142, the node stabilizer is a one-dimensional torus. Its
cocharacter lattice has Frobenius action by \(+1\) in the split case
and \(-1\) in the nonsplit case.

`TorusCoordinate k c σ split` describes the resulting action on
geometric points. For a homomorphism \(c:P\to B\) of commutative groups
it gives an injection \(i:\bar k^\times\to P\) with image \(\ker c\).
With \(\epsilon=1\) if `split` is true and \(\epsilon=-1\) otherwise,
the coordinate satisfies
\[
 \sigma(i(t^q))=i(t^\epsilon).
\]
Indeed geometric Frobenius acts on the coefficient by the inverse of
the \(q\)-power map and acts on the chosen geometric cocharacter by
\(\epsilon\). This condition concerns only the kernel. A splitting of
the ambient extension is unnecessary.

`TorusKernelStatement` asserts that every element of the kernel is
\(a\sigma(a)^{-1}\) for some \(a\) in the kernel and that the subgroup
of fixed points is finite of order \(q-\epsilon\). To see why, write
\(a=i(t^q)\). The Lang expression becomes \(i(t^{q-\epsilon})\), and
every element of \(\bar k^\times\) has a \((q-\epsilon)\)-th root.
The fixed points correspond to the roots of unity of that order.
There are exactly \(q-\epsilon\) of them since the characteristic of
\(k\) divides \(q\) and hence is prime to \(q-\epsilon\).
