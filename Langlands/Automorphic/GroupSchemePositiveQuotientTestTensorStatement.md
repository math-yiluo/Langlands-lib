# Compactly supported tensors on the positive split-centre quotient

`GroupSchemePositiveQuotientTestTensorStatement` identifies the two
descriptions of the compactly supported smooth test space used in
Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §9.1,
following (9.2), printed p. 240 (PDF p. 252). The positive central image
and its identification with the norm-one quotient use §2.6, (2.19)–(2.22)
and Lemma 2.6.2, printed pp. 68–69 (PDF pp. 85–86).

The statement uses an affine, locally finite type group scheme over a
number field, a smooth relative dimension and an embedded
`NormOneLieAtlas` on the infinite norm-one subgroup. It takes a map from
a finite-rank split torus to the centre for which restriction of
rational characters is injective with finite-index image. The product
coordinates are those of `normOneProduct`. Write \(D(x,y)\) for the
norm-one point with infinite norm-one coordinate \(x\) and finite
adelic coordinate \(y\).

For a continuous compactly supported complex function \(f\) on the
norm-one group, the quotient test condition is equivalent to a finite
sum of separated products \(f(D(x,y))=\sum_j a_j(x)b_j(y)\). Each \(a_j\)
is smooth in the supplied atlas and compactly supported. Each \(b_j\)
is a `SchwartzBruhat` function on the finite adelic group, meaning
locally constant and compactly supported.

The proposition also gives the concrete sum

\[
 f(D(x,y)) = \sum_{q\in S} f(D(x,q.\mathrm{out}))\,\mathbf{1}_{q}(y).
\]

Here \(L\) is a compact open subgroup of the finite adelic group, \(S\)
is a finite set of left cosets \(q=bL\), \(q.\mathrm{out}\) is a chosen
representative, and \(\mathbf{1}_{q}\) is its coset indicator. The
displayed slices are compactly supported and smooth. In the forward
direction the finite set comes from the projection of the compact
support into the discrete coset space. In the converse direction,
compact support makes the local constancy of each finite factor uniform
under both finite translations. This identifies the algebraic tensor
image for the compactly supported tests.

Literature ID `getz-hahn-2024-automorphic-representations`.
Retained PDF SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
