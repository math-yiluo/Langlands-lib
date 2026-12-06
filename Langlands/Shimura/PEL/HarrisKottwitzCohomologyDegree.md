# The degree bound for Harris relative Lie algebra cohomology

`HarrisKottwitzCohomologyDegreeStatement` has two parts. The first is
`finrank_archimedeanTangent_le`. Let \(\mathfrak k_{\mathbb C}\)
(`complexArchimedeanCentralizerLie`) be the complex Lie algebra of the
Hodge centralizer \(K_\infty\). Then the complex tangent quotient
\(\mathfrak g_{\mathbb C}/\mathfrak k_{\mathbb C}\) has dimension at most
\(2(n-1)\). The second is
`subsingleton_relativeCohomology_of_degree`. For every real
representation in the Harris real test function statement and every
algebraic coefficient, the relative cohomology vanishes in every degree
above \(2(n-1)\).

Here \(K_\infty\) is the whole centralizer in the real similitude group of
the Hodge homomorphism \(h_0\) on \(\mathbb C\). It is compact modulo the
positive split centre. Its real Lie algebra \(\mathfrak k\)
(`archimedeanCentralizerLie`) consists of all elements of the real
similitude Lie algebra that commute with \(h_0(z)\) for every
\(z\in\mathbb C\). This includes the real scalars, which span the split
central direction. The quotient is by the complex span
\(\mathfrak k_{\mathbb C}\) of \(\mathfrak k\).

## The tangent bound

In the Harris real charts the multiplier-one unitary factor has signature
\((n-1,1)\) at the distinguished real place and is definite at every other
real place. Projection to the upper off-diagonal column at the
distinguished place is a real-linear map from the real similitude Lie
algebra \(\mathfrak g_{\mathbb R}\) to \(\mathbb C^{n-1}\). The defining
relation \(X+JX^*J=r\cdot 1\) of the real similitude Lie algebra expresses
the opposite off-diagonal row through the conjugate of that column. If the
column vanishes, both off-diagonal blocks vanish and the matrix commutes
with the diagonal Hodge homomorphism at the distinguished place. At the
other places the Hodge homomorphism is scalar. So the kernel \(S\) of the
column projection lies in \(\mathfrak k\).

The real-linear map \(X\mapsto[1\otimes X]\) from \(\mathfrak g_{\mathbb R}\)
to \(\mathfrak g_{\mathbb C}/\mathfrak k_{\mathbb C}\) therefore kills \(S\)
and descends to the quotient \(\mathfrak g_{\mathbb R}/S\). Its complex
scalar extension \(\mathbb C\otimes_{\mathbb R}(\mathfrak g_{\mathbb R}/S)\to
\mathfrak g_{\mathbb C}/\mathfrak k_{\mathbb C}\) is surjective, because the
pure tensors \(z\otimes X\) span \(\mathfrak g_{\mathbb C}\). The quotient
\(\mathfrak g_{\mathbb R}/S\) is identified with the image of the column
projection, a real subspace of \(\mathbb C^{n-1}\). Its real dimension is
therefore at most \(2(n-1)\). This bounds the complex dimension of the
scalar extension and hence of \(\mathfrak g_{\mathbb C}/\mathfrak k_{\mathbb C}\).

## Vanishing in high degree

A relative cochain vanishes if one argument lies in
\(\mathfrak k_{\mathbb C}\), the Lie algebra of the Hodge centralizer used
by the Harish-Chandra pair. Choose a vector space complement to
\(\mathfrak k_{\mathbb C}\) and decompose all arguments. Every term
containing an argument from \(\mathfrak k_{\mathbb C}\) vanishes. In degree
above the dimension of the complement there is no injective tuple of basis
indices, so the restricted alternating map is zero.
`subsingleton_cochains_of_degree` gives this vanishing for the cochains of
the Harris pair with arbitrary group and Lie algebra actions on the
coefficient space. It implies that the cocycles and cohomology with the
Harris tensor product actions are subsingletons above degree \(2(n-1)\).

## Sources

The cochain convention is that of A. W. Knapp and D. A. Vogan,
*Cohomological Induction and Unitary Representations* (1995), equation
(2.127a), printed pp. 164–165 (PDF pp. 186–187). There the relative
cochains are \(\operatorname{Hom}_K(\Lambda^q\mathfrak p,V)\) for an
invariant complement \(\mathfrak p\), and they vanish above
\(\dim\mathfrak p\).

The single indefinite signature \((n-1,1)\) at one real place, with
definite unitary groups at the others, is the hypothesis of M. Harris,
*Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39 (1999), §1, printed p. 301 (PDF p. 3). The
general signature description of the unitary factors and the Hodge
centralizer \(K_\infty\) are in R. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §1, printed pp. 654–655 (PDF pp. 2–3). The
cohomological application is Lemma 3.2, printed p. 659 (PDF p. 7), whose
alternating sum runs through the degrees bounded here.
[Original article](https://doi.org/10.1007/BF02100620)
