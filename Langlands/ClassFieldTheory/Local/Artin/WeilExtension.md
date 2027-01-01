# Norm compatibility of the actual local Weil subgroups

`WeilExtensionNormStatement` takes a finite separable extension \(E/K\)
of nonarchimedean local fields in `Type`, with compatible valuations,
continuous field embedding and a common separable closure \(\Omega\)
in any universe. The two `IsSepClosure` instances and `IsSepClosed`
make the projections available directly. Separability in a tower and
separable closedness give the latter two from `IsSepClosure K Ω`.
The extension need not be normal or tamely ramified.

An arithmetic Artin lift of \(x\in E^\times\), viewed over \(K\), is
an arithmetic lift of \(N_{E/K}x\). There is a continuous group embedding
\(i:W_E\to W_K\) inducing restriction of scalars on the Galois projection.
Its image consists of all elements whose projections fix \(E\) pointwise.
It multiplies the integer geometric degree by the residue field degree.
For any functions \(r,s\) satisfying the geometric finite-symbol
normalization over \(K,E\), respectively, the equality
\(r(i(w))=N_{E/K}s(w)\) holds. The single-field existence assertion
is `GeometricWeilReciprocityStatement`.

This derived input uses the setting of Kaletha, *On L-embeddings and
double covers of tori over local fields*, §2 p. 1235 and the stabilizers
in Lemma 3.4.4 pp. 1244–1245. The geometric convention is the Library’s.
The assertion generalizes the subgroup and degree comparison of
`Weil.Local.ExtensionWeil` to a common separable closure in arbitrary
characteristic. Its norm assertion is motivated by
`restrictNormalHom_arithmeticFiniteArtin_normUnits`, applied to the
inverse argument for geometric symbols. It compares an inclusion of
Weil groups with a norm on multiplicative groups. It makes no assertion
about group transfer in the opposite direction.
