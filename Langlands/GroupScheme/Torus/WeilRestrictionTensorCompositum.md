# Weil coefficient tensors after a change to a compositum

For intermediate fields \(K\) and \(B\) in a common extension of \(F\),
`coprimeCompositumAlgEquiv` identifies \(K\otimes_F B\) with the compositum
as a \(K\)-algebra under the coprime degree hypothesis. Multiplication is an
isomorphism by linear disjointness, and the displayed formula on pure
tensors gives its effect in the common field.

More generally, for an algebra identification \(K\otimes_F B\simeq P\)
and a \(K\)-algebra \(R\), `identifiedBaseChangeTensorEquiv` identifies
\(B\otimes_F R\) with \(P\otimes_K R\). It sends \(b\otimes r\) to the
image of \(1\otimes b\) tensored with \(r\). The identification commutes
with \(K\)-algebra maps on the second factor. When the two coefficient
inclusions into \(R\) agree, it also preserves diagonal evaluation.

The norm comparisons `tensorNorm_identifiedBaseChange` and
`tensorNormUnits_identifiedBaseChange` concern
`Langlands.Algebra.tensorNorm` and `Langlands.Algebra.tensorNormUnits`.
These are Mathlib's `Algebra.norm R` applied after swapping the tensor
factors, so that \(R\) is the coefficient ring, and its restriction to
units. The two theorems state

\[
 \operatorname{tensorNorm}_{K,P,R}(\varepsilon(x))
 =\operatorname{tensorNorm}_{F,B,R}(x)
\]

for the comparison \(\varepsilon\) and every \(x\) in \(B\otimes_F R\), and
the same equality for units. No finiteness or freeness is assumed, and
`Algebra.norm R` has its Mathlib definition: it is the determinant of
multiplication when the \(R\)-algebra has a finite \(R\)-basis and is
constantly \(1\) when no finite \(R\)-basis exists. The comparison
\(\varepsilon\) induces an isomorphism of \(R\)-algebras between
\(R\otimes_F B\) and \(R\otimes_K P\), so one side has a finite
\(R\)-basis exactly when the other does. When they do, in particular
when \(F\) is a field and \(B\) is finite-dimensional over \(F\), as for
finite field extensions, the theorems say that the comparison preserves the
ordinary determinant norm. Without a finite \(R\)-basis both sides equal
\(1\) by convention, even where a finite locally free algebra of
nonconstant rank has a determinant norm with another value.

These are internal consequences of the multiplication isomorphism for
linearly disjoint fields, the canonical Weil tensor comparison
`tensorNorm_baseChange`, and the invariance `Algebra.norm_eq_of_algEquiv`
of `Algebra.norm R` under isomorphisms of \(R\)-algebras. Naturality and
diagonal evaluation are checked on pure tensors and extended by additivity.
