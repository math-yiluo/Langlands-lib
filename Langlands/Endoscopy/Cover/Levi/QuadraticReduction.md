# Quadratic norms under a signed reduction

`QuadraticReductionStatement` states the quadratic character identity in
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), Corollary 5.3.3(4), p. 1264, in the norm
notation of `CoverDatum`. This is the local arithmetic input to the
inflation of χ-data in Corollary 5.3.4, p. 1265.

Take a locally compact nontrivially normed field `F`, a normed finite
Galois extension `K/F`, and a signed Galois-equivariant surjection `π`
between the index sets of two cover data over `K`. Only the actions on
the finite index sets enter the assertion. The torus labels may have
multiplicities. The statement needs no map between the underlying tori.

Write \(b=\pi(a)\). For a symmetric index \(a\), put
\[
 L=F_a,\qquad B=F_{\pm a},\qquad M=F_b,\qquad C=F_{\pm b}.
\]
These are the fixed fields in `K` of the respective stabilizers of an
index or an unordered pair. Both \(L/B\) and \(M/C\) are quadratic since
a flip of \(a\) also flips \(b\). On the units of \(B\), `π.norm a` is
\(N_{B/C}\) by Corollary 5.3.3(3), as formulated in `ReductionNormsStatement`.
The claim is that for every \(x\in B^\times\),
\[
 N_{B/C}(x)\in N_{M/C}(M^\times)
 \quad\Longleftrightarrow\quad x\in N_{L/B}(L^\times).
\]
Indeed `IsNorm` asks whether the element is a product of a unit and its
image under a flip. This is precisely membership in the quadratic norm
group. The equivalence expresses equality of the quadratic signs since
each is one on the corresponding norm group and minus one elsewhere.
There is no condition on an asymmetric source index, even above a
symmetric target index.

The statement is independent of any supplied reciprocity or χ-data.
In the nonarchimedean case the norm compatibility of finite Artin symbols
and the restriction isomorphism of Corollary 5.3.3(2) explain the
biconditional. In the archimedean case a symmetric index already requires
a nontrivial Galois action. The Galois group has order two, so the two
index fields agree and both pair fields are the base field.
