# The geometric lemma for a covering Borel subgroup

`BorelCoverDatum` assembles a continuous homomorphism from a group \(E\) to
\(\mathrm{GL}_r(F)\) with \(n\)-torsion kernel, a continuous homomorphic section over
the upper unipotent subgroup, and a semidirect decomposition \(P=M\ltimes U\)
in \(E\). Here \(P\) and \(M\) are the preimages of the upper triangular and diagonal
groups, and \(U\) is the image of the section. The datum includes closedness of \(U\),
continuity of the Levi projection, exhaustion of \(U\) by compact subgroups and
the assumption that \(n\) is nonzero in \(F\).

For \(x\) over the permutation matrix of \(w\), the stabilizer is
\(H=P\cap xPx^{-1}\). It contains \(M\), and `coefficientProjection_levi`
identifies its coefficient projection on \(M\) with \(l\mapsto x^{-1}lx\).
For \(h\) in \(U\cap H\), the polynomial root of its projection stays in
the linear unipotent intersection. Applying the unipotent section yields
an \(n\)-th root of \(h\) in \(U\cap H\). Its coefficient projection has
trivial image in the diagonal group, since the conjugated matrix is
unipotent. The \(n\)-torsion hypothesis now forces the coefficient
projection of \(h\) to be \(1\).

The projection identifies \(U\) and \(U\cap H\) with the corresponding
linear subgroups, as used in `kerEquiv` and `intersectionEquiv`. Over a
nonarchimedean local field, `orbitScalar_eq_one` uses these equivalences
to compute the split-kernel Haar ratio and the two half moduli. For \(l\)
over the diagonal entries \(t\), the ratio is \(a/c\), where \(a\) is the
modulus on the full upper unipotent group at \(t\) and \(c\) the modulus on
the intersection at \(t\). The remaining scalars are the inverse half
modulus at \(t\) and the positive half modulus at \(t\circ w\). Their
product with the ratio is \(1\) by the root-product identity.

`orbitGradedIso` uses the split-kernel quotient integral and the trivial
action on the intersection to identify the normalized orbit piece at
\(x\) with \(\tau\circ\operatorname{Ad}(x^{-1})\) for each smooth \(M\)-representation
\(\tau\). For a locally compact Hausdorff nonarchimedean and \(\sigma\)-compact \(E\)
with compact \(P\backslash E\) and an ordered double-coset enumeration,
`jacquetGradedIso` composes that identification with the Jacquet support
filtration and the orbit-coinvariants comparison.

This is the singleton-block orbit computation in the normalized version of
Kazhdan and Patterson, *Metaplectic forms* (1984), Proposition I.2.1.
The filtration comes from Bernstein and Zelevinsky (1977), Theorem 5.2.
Kaplan and Szpruch, *A note on the representation theory of central extensions
of reductive p-adic groups* (2023), §3, printed p. 4369, explain the
cancellation of the normalized modulus on finite central extensions.
