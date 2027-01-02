# Arithmetic reciprocity on a finite Weil kernel

Let \(K/F\) be a finite Galois extension of nonarchimedean local fields
in `Type`, with compatible valuations (`ValuativeExtension`) and continuous
inclusion. Take a common separable closure \(\Omega\) of arbitrary universe
size as in `WeilKernelStatement`. Write \(q:W_F\to\operatorname{Gal}(K/F)\)
for restriction of the actual Weil projection and \(N=\ker q\).

`IsArithmeticKernel` requires that for each \(n\in N\) its projection,
regarded as an automorphism over \(K\), acts on every finite abelian
subextension according to the arithmetic Artin symbol of \(r(n)\).
`WeilKernelStatement` asserts that there is a continuous open surjective
homomorphism \(r:N\to K^\times\) satisfying this condition and that the
condition determines even the underlying function uniquely. Its kernel
is the closure of the commutator subgroup of \(N\). For \(w\in W_F\)
and \(n\in N\), the statement gives

\[
 r(wnw^{-1})=q(w)\bigl(r(n)\bigr),\qquad
 \deg_F(n)=-f(K/F)\,v_K(r(n)).
\]

Here the degree is geometric and \(v_K\) is normalized. The minus sign
comes from inverting the geometric reciprocity map, as in
`Weil.Local.FiniteGaloisReciprocity`. This is the normalization for the
arithmetic pushout of the Weil extension. The statement makes no claim
about its cohomology class.

This is a derived local class field theory input. The image description
in `WeilExtensionNormStatement` suggests identifying \(N\) with \(W_K\),
then applying `GeometricWeilReciprocityStatement` and semilinear naturality
of finite symbols. The local setting and the use of reciprocity for
stabilizers are motivated by Kaletha, *On L-embeddings and double covers
of tori over local fields*, §2 p. 1235 and Lemma 3.4.4 pp. 1244–1245.
The sign conventions here are those of the Library.
