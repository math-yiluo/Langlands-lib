# Covariant distributions on principal products

`AdjointDescent.slice` is a distributional form of descent for the pullback convention
\(D(f(g\cdot))=\chi(g)D(f)\). Here `Cov` denotes this identity. `Kernel` means that a test is killed by every covariant form supported on one orbit of a regular point. Support on a set means vanishing on all tests which vanish there.

## The two averages

Let \(j:H\to G\) be a closed embedding. On a product \(G\times Y\) write
\(z h=(g j(h),h^{-1}y)\) for \(z=(g,y)\). Suppose the fibers of an open continuous surjection \(\pi\) are precisely these right orbits. The Library's `exists_principalProductAveraging` gives a surjection \(P\) on tests. The two relevant operations are

\[
 (Pa)(\pi(z))=\int_H a(z h)\,dh,\qquad
 (Qa)(y)=\int_G \chi(g^{-1})a(g,y)\,dg.
\]

`Principal.average` implements \(Q\). Local constancy of the character allows multiplication by its values and their inverses on tests. Right translation of the input by \(h\) preserves \(P\) and changes \(Q\) by pullback along \(h^{-1}\) and the scalar \(\chi(j(h))\). Left translation by \(k\) in the first coordinate acts on \(P\) by pullback along the induced left action, and on \(Q\) by \(\chi(k)\).

`Principal.descend` starts with a covariant distribution \(D\) downstairs. Applying \(DP\) after multiplication by \(\chi(g)\) gives a left invariant form in the first variable. `haarTensorFactorization` and Fubini give \(DP=RQ\). To see covariance of \(R\), lift an arbitrary test through \(Q\) using a compact clopen test of Haar integral one times the character, then use right translation.

## Ascent with support control

Suppose \(L\) is right invariant and supported on \(\pi^{-1}Z\). `Principal.vanish` shows that \(L(a)=0\) whenever \(Pa\) vanishes on \(Z\). Choose \(b\) with \(Pb=1\) on the compact image of the support of \(a\) by lifting a compact clopen cutoff. The test \((z,h)\mapsto a(z)b(zh)\) has compact support because its first coordinate is restricted to a compact set and \(j(h)\) lies in a compact set of quotients of first coordinates. Closed embeddedness of \(j\) bounds \(h\) in a compact set. Fubini, right invariance of \(L\), and inversion invariance of \(dh\) give

\[
 L(a)=L(a\,(Pb\circ\pi))=L(b\,(Pa\circ\pi))=0.
\]

For a covariant form \(S\) on the slice the two factors from right translation cancel in \(L=SQ\). If the product over its support maps into \(Z\), the preceding vanishing applies. `Principal.ascend` factors \(SQ\) through \(P\) using a linear section. The resulting distribution is supported on \(Z\), and the left translation formula gives covariance.

## Application to tests

`slice` restricts the actions to invariant clopen sets \(U\) and \(\Omega\). The hypothesis on elements carrying one slice point to another identifies the fibers of \((g,u)\mapsto g i(u)\). Lift the ambient test restricted to \(\Omega\) through \(P\). Its \(Q\)-average extended by zero from \(U\) lies in the smaller kernel by ascent, using preservation of regularity on \(U\). Orbits missing \(U\) contribute zero directly. Descent and density on the smaller space then give vanishing of the original pairing.

`Kernel.cut` uses constancy of an invariant clopen indicator on each orbit. `glue` combines the resulting local statements by `clopenDensityGluing_of_cutoffs`.

`product_density` handles an additional factor with trivial action. Under an equivariant product homeomorphism, assuming regularity depends only on the second variable, restriction to a first-coordinate fiber and multiplication by a test in that coordinate both preserve the orbit criterion. The curried test is locally constant, so around each point of support the fibers are identical. After cuts in the first coordinate the fibers are scalar multiples of the original ones. On such a set the scalar is recovered by evaluating at a fixed nonzero value of the common fiber and dividing by that value. Thus the cut test factors as a product and density in the second coordinate applies. Clopen gluing finishes the argument.
