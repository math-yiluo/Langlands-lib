# Local correspondence detected by nonzero transfer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.12, p. 773, discard endoscopic classes with no correspondent.
In VII.3.7, p. 794, the argument uses a nonzero transfer at an individual
parameter. The distinction matters because collecting parameters into a
single class can introduce cancellation.

## Local support

For a transfer term \(e\), `Term.Germs` gives a proper filter of stable
orbital indices near each endoscopic stable class \(Q\) at \(V\). The
regular indices of the matching relation detect vanishing there. If
\(Q\) corresponds to no ambient class, the regular matching rows have
empty support sufficiently near \(Q\). These are local geometric inputs.
`SupportedAt Q d` means that the stable functional obtained from \(d\)
by the chosen section annihilates all stable tests vanishing near \(Q\).
For a stable \(d\) this is support of its descent to the stable quotient.
The definition itself concerns the chosen section and makes no assertion
of independence for arbitrary functionals.

Under these assumptions, nonvanishing of the weighted transfer of \(d\)
forces \(Q\) to correspond to an ambient stable class. The weight and
transfer are those of `Term.weightedMap`.

## Two applications

`LocalDiagrams` consists of surjectivity of the local stable parameter map
for inner occurrences, compatibility of localization with the norm,
finiteness of the local fibres and compatibility of class correspondence
with the norm as in VII.1.8 (i), p. 766. Assume these data.

* With the indicated support at each \(Q\) for the stable class
  coefficients, the preceding implication gives the remaining vanishing
  clause of `EndoscopicLocalization` in VII.1.12.
* For a family \(d(Y)\), assume support at \(Q\) whenever \(Y\) localizes
  to the parameter of \(Q\). A nonzero transfer of the sum over the norm
  fibre of \(X\) gives a parameter \(Y\) in that fibre with individually
  nonzero weighted transfer. There are corresponding classes \(Q,O\)
  whose parameters at \(V\) are the localizations of \(Y,X\), respectively.

The second assertion uses the `finsum` convention for the norm fibre.
It does not require a separate proof that this fibre is finite.
