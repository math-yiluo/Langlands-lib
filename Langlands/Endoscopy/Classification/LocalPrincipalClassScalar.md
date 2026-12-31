# Scalar factors in principal class descent

`PrincipalData.ScalarClasses` is the intermediate condition obtained by
evaluating the translated factors of [principal class descent](LocalPrincipalClasses.md)
with the [central translation law](LocalPrincipalTranslatedFactors.md).
It keeps the four right invariance hypotheses of `ClassDescent`,
the levels, compactness, eventual quantifier, lists of rows, source maps and
both class covers. It replaces the geometric factor condition by the equation

\[
  R.\mathrm{factor}(\iota_{bj}y)
  = \chi(b)^n\,L_{bj}.\mathrm{factor}(y)
\]

in the units of the complex numbers. Here \(b\) is a Weyl label, \(j\) an
index in the list for that label, and \(y\) a source orbit in that row.

`PrincipalData.ClassDescent.scalar` assumes `TranslatedFactorsStatement`.
After taking the levels and the eventual bound from class descent, the proof
uses that statement separately for every label and list entry. Its conclusion
holds for all the source orbits at once. No new choices of levels or changes
to the bound are needed. This implication does not construct the geometric
class data.
