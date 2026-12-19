# Adjoint determinants and compact support on a closed orbit

`lieFactors` proves the two independent assertions of
[`LieFactorsStatement`](LieFactors.md). They concern the determinant and
integrand in the weighted Lie integral of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §3.6, p. 139, in the comparison of §5.7,
pp. 157–158. The determinant comparison also occurs in the Jacobian
calculation on p. 146. Neither assertion compares the unit tests on two
Lie algebras.

## The quotient by the kernel

Write \(a=\operatorname{ad}(x)\) on \(A\) and \(b=\operatorname{ad}(y)\)
on \(B\). Let \(d:B\to A\) be the given injective Lie homomorphism and
\(e\) the Lie automorphism with \(e(x)=z+d(y)\) for central \(z\).
For \(f=e^{-1}d\), bracket preservation gives

\[
e(a(f(t)))=[z+d(y),d(t)]=d(b(t))=e(f(b(t))).
\]

Hence \(af=fb\). Since \(f\) is injective, \(f^{-1}(\ker a)=\ker b\).
The induced map \(B/\ker b\to A/\ker a\) is therefore well defined and
injective. For any \(s\in A\), `SpansModuloCenter` gives \(t\in B\)
such that \(e(s)-d(t)\) is central. Thus \(s-f(t)\in\ker a\), proving
surjectivity. The two induced endomorphisms are conjugate by this
linear equivalence, as one checks on representatives. `LinearMap.det_conj`
now gives equality of `lieDiscriminant` over the ground field, before
taking absolute values or square roots.

## The orbit test

Let \(H\) be the stabilizer of \(x\). Closedness of the orbit in the
locally compact Hausdorff space makes the orbit locally compact Hausdorff.
The open mapping theorem for transitive actions of sigma-compact groups
makes \(g\mapsto g\cdot x\) open onto the orbit. After inversion, this map
descends to a continuous open map

\[
\phi:H\backslash G\longrightarrow G\cdot x,\qquad Hg\longmapsto g^{-1}\cdot x.
\]

Equality of the images of \(Hg\) and \(Hh\) gives \(hg^{-1}\in H\),
and \(g\cdot x\) is the image of \(Hg^{-1}\). This proves bijectivity.
Composing with the closed inclusion of the orbit gives a closed embedding
into the ambient space.

For a compact open set \(U\), the inverse image of \(U\) under this
embedding is compact and closed. It contains the closure of the nonzero
set of the integrand. The orbit test is continuous because \(U\) is
clopen. Each fibre of the vertex family pulls back to a union of open
sets \(gK\) by right \(K\)-invariance. The quotient topology therefore
makes the family locally constant, and so is its Arthur weight. The
product with the test is continuous with compact support, hence integrable
for the given locally finite Borel measure on \(H\backslash G\).

The cited edition is `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
