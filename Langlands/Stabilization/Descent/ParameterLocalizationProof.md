# Regrouping the global coefficients over localization fibres

`System.Parameters.parameterLocalization` proves
`System.Parameters.ParameterLocalizationStatement`, following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.12, pp. 772–774. The names below are relative to
`Langlands.Stabilization.Descent.GeometricCoefficients`.

Fix a local stable class \(O\) and put
\(B_O=\{\mathcal X\mid\operatorname{loc}_V(\mathcal X)=\chi_V(O)\}\).
Under `RationalLocalization` at every entry and `EndoscopicLocalization`
for the system, each of the families \(D=A,A^{\mathcal E},SA\) has
finite support on \(B_O\) and satisfies
\[
  \sum_{\mathcal X\in B_O} D(V,\mathcal X) = D(V,O).
\]
The assertion for \(SA\) concerns quasi-split inner entries. Here
`SumsOn` records both the support bound and the equality, so no
finiteness assumption on \(B_O\) itself is needed.

## Finite support through both orders of summation

`SumsOn.partition` takes finitely many fibres with distinct labels.
Their finite supports are disjoint. Summing over the union of these
supports computes the sum over the full preimage of the labels.
In the reverse direction, `SumsOn.push`
starts from a finite support over a preimage and takes its image in the
label set. Any nonzero fibre sum must have a label in this finite image.
Summing the filtered parts of the original support recovers its sum.
This works even if the set of all labels is infinite.

The other lemmas on `SumsOn` take unions of supports when subtracting
or taking a finite total and retain a bound on the support when applying
a linear map.

## Rational and endoscopic terms

For `Input.Parameters.invariant_sums`, assemble the global rational
classes over the finitely many local rational classes in \(O\) using
the assumed formula of VI.2.7 (pp. 641–642). The compatibility in
`RationalLocalization` from VII.1.4 (p. 757) identifies their union
with the preimage of \(B_O\) under `label`. Regrouping by `label`
gives (i).

For each endoscopic datum, `lower_sums` starts with the induction
hypothesis for the lower stable distribution. Local surjectivity
at the quasi-split inner lower entry (VII.1.3–4, pp. 756–757)
realizes the localization of any lower parameter by a class \(Q\).
The local embeddings at the places of \(V\) give `chiV_injective`,
so \(Q\) is unique. The commuting square for the endoscopic maps
of VII.1.7 (pp. 763–765) then
identifies the preimage of the upper fibre with the disjoint union of
the fibres over the finite `localFibre`. `term_sums` regroups these
parameters by the global endoscopic map and applies the weighted
transfer. It restricts the resulting class sum to the corresponding
classes. Indeed, any omitted \(Q\) corresponding to some \(R\)
would force \(\chi_V(R)=\chi_V(O)\) by the assumed inclusion from
VII.1.8(i) (p. 766).
Injectivity would give \(R=O\), contradicting the omission.
Consequently each omitted class has zero weighted transfer by
`EndoscopicLocalization`. This is where the proof uses the vanishing
on p. 773. It applies to the transfer of the class sum, allowing
cancellation among the individual parameter contributions.

## Recursion

`transferred_sums` adds the finite family of endoscopic terms.
For (iii), `SA_sums` uses well-founded induction on
\(\dim G_{\mathrm{SC}}\), unfolds the two stable recursions and
subtracts this sum from (i). For (ii), the transferred sum now
suffices outside the quasi-split inner case. In the inner case
the principal term cancels the subtraction both on classes and on
parameters, so (i) applies again. The parameter cancellation
`System.Parameters.AE_inner` also gives the last conclusion of the
theorem, the remark after VII.1.10(3) on p. 769.
