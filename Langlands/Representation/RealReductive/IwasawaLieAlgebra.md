# The Lie algebra splitting for Iwasawa decomposition

Let \(\mathfrak g\) be the Lie algebra of a linear real reductive group, with
self-adjoint part \(\mathfrak p\) and skew-adjoint part \(\mathfrak k\) for the
positive involution \(\dagger\). The restricted root-space decomposition in
Wallach, *Real Reductive Groups I* (1988), §2.1.6, gives the Lie algebra splitting
used for Iwasawa multiplication. The Lean proof works with real eigenspaces of
\(\operatorname{ad}H\) for a single \(H\in\mathfrak p\).

The positive trace form on the ambient algebra makes left and right
multiplication by \(H\) self-adjoint, so their difference
\(\operatorname{ad}H\) is self-adjoint on \(\mathfrak g\).
`iSup_eigenspace_ad_eq_top` applies the real spectral theorem. The involution
interchanges the \(\mu\) and \(-\mu\) eigenspaces, so the positive sum
\(\mathfrak n\), the zero eigenspace and \(\mathfrak n^\dagger\) span
\(\mathfrak g\), with \(\mathfrak n\) disjoint from the other two together.

For regular \(H\) in a maximal abelian subspace \(\mathfrak a\subseteq\mathfrak p\),
the self-adjoint part of any vector centralizing \(H\) also centralizes \(H\).
Regularity makes this part centralize \(\mathfrak a\), so maximal abelianness
places it in \(\mathfrak a\). The skew-adjoint part belongs to \(\mathfrak k\).
For \(Y\in\mathfrak n\), the difference \(Y^\dagger-Y\) also belongs to
\(\mathfrak k\). These identities give the spanning direction of
`isCompl_iwasawaSpace_realKAlgebra`. For disjointness, if \(X+Y\) is
skew-adjoint with \(X\in\mathfrak a\) and \(Y\in\mathfrak n\), then
\(Y=-2X-Y^\dagger\). The eigenspace splitting forces \(Y=0\), and the
self-adjoint and skew-adjoint splitting forces \(X=0\).

`compactLieAlgebra_eq_map_realKAlgebra` identifies the ambient Lie algebra of
the realized compact subgroup with the image of \(\mathfrak k\). A unit \(u\)
in the realization is in this subgroup exactly when \(u^\dagger=u^{-1}\).
The characterization of the subgroup Lie algebra by one-parameter
exponentials reduces the assertion to differentiating
\(\exp(tX^\dagger)=\exp(-tX)\) at zero in one direction and exponentiating
\(X^\dagger=-X\) in the other.
