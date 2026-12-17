# Model Frobenius and the constant Weil sheaf

`Langlands.Ngo.Counting.compactFrobenius_comparison` proves
`CompactFrobeniusStatement`. Let \(X\) be separated of finite type over
\(k=\mathbf F_q\) and let \(\ell\) be a prime different from the
characteristic. In every integer degree \(i\), the proof constructs a
\(\overline{\mathbf Q}_\ell\)-linear equivalence from `compactGroup` of
\(X_{\bar k}\) to compactly supported cohomology of `WeilSheaf.adicConstant`.
It carries pullback by the base change of the model's \(q\)-power Frobenius
to the action of geometric Frobenius.

## A common finite-field model

Write \(a:X\to\operatorname{Spec} k\) and let \(U\) be the adic unit on
\(X\), which is lisse. Put \(A_i=H^i(Ra_!U)\), represented on the finite
field by `WeilComplex.lowerShriekHomologyAdicOfLisse`. The common middle
space is
\[
  \Gamma(\operatorname{Spec}\bar k,x^*A_i),\qquad
  x:\operatorname{Spec}\bar k\longrightarrow\operatorname{Spec} k.
\]
Its operator is `galoisGlobalSections` for \(\sigma\), the geometric
Frobenius of \(\operatorname{Spec}\bar k\). The equality \(x\sigma=x\)
provides the transport after pulling back a section.

`unitIso` identifies the derived unit with \(U\) placed in degree zero.
It uses the comparisons for the derived quotient and the single complex,
then the unit isomorphism for the equivalence from adic sheaves to
condensed module objects. Applying lower shriek and homology, followed by
the inverse counit of that equivalence, gives `compactHomologyIso`.
This identifies the homology of `compactUnit` over \(k\) with the condensed
model of \(A_i\).

## From the model operator to the middle space

The graded Hom defining `compactGroup` uses shift \(-i\). Naturality of
`gradedHomIsoPointSections` in `Langlands.Geometry.LambdaAdicWeilPointCohomology`
therefore identifies `compactFrobenius` with the map on sections of homology
in degree \(i\). By `compactHomologyConjugate`, this action is conjugate to
the action on the homology of the stalk obtained by geometric base change
of `compactUnit` with its identity structure. The compactification argument
that makes this identification valid for nonproper schemes is in
[CompactFrobeniusModel](CompactFrobeniusModel.md).

`sections_comparison` combines the [stalk calculation](CompactFrobeniusStalk.md)
with [the comparison of condensed and adic sections](CompactFrobeniusSections.md).
The first gives an intertwining isomorphism on homology and identifies the
action on sections with pullback. The second gives a linear equivalence
carrying that pullback to `galoisGlobalSections`. In `point_comparison` the
inverse of \(\sigma\) is the map induced by raising field elements to their
\(q\)-th powers, as required by the model comparison at exponent one.
`compact_conjugate` composes the resulting isomorphisms in the category of
modules over \(\overline{\mathbf Q}_\ell\).

## From the middle space to Weil cohomology

[CompactFrobeniusAdic](CompactFrobeniusAdic.md) identifies the other operator.
The homology Weil sheaf of the compact direct image of the constant sheaf
is the geometric fibre pullback of \(A_i\). Transport to the geometric stalk
on the base identifies its Frobenius on global sections with the middle
operator. The lemma `compose` converts the first conjugacy into a linear
equivalence and composes it with this last intertwiner. The final theorem
uses the structure map of the given object of the over category for the
scheme's \(k\)-structure.
