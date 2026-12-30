# Evaluating a normalized operator at a regular parameter

The module `Langlands.Endoscopy.GenericIntertwining.RegularNormalizedEntry`
identifies the holomorphic value used in `SameLeviFamily.normalizedValue`
with ordinary division where the latter is regular. This is a consequence
of the compact-picture definitions in `SameLeviContinuation` and
`BlockHolomorphicEntry`. It applies independently of the choice of
normalizing factors and measures.

Fix an ordered pair \(P,Q\) in the set \(S\) of decompositions with
Levi \(M\). Write \(J(s)=J_{Q\mid P}(s)\) and \(r(s)=r_{Q\mid P}(s)\).
`SameLeviFamily.RegularQuotientAt` requires that the entry \(J\)
be holomorphic on flat sections at \(s_0\), that \(r\) be analytic
there and that \(r(s_0)\ne0\). This only tests the forward entry.

## Existence on a regular set of pairs

If every pair in \(S\times S\) satisfies this condition at \(s_0\),
`SameLeviFamily.isNormalizedValue_of_regular` proves that the selected
family is a normalized value there. Use the pointwise quotient as a
witness. `LeviParabolic.HolomorphicEntryAt.smul` multiplies the coefficients
in each finite flat expansion by an analytic scalar, here \(1/r\).
The witness agrees with the pointwise formula by definition everywhere,
including where Lean assigns a totalized inverse. Only its germ at
\(s_0\) is required to be holomorphic. The definition of the selection
then gives a witness for the chosen family, since extension by zero
preserves all entries on \(S\times S\). This argument works for infinite
\(S\) as well.

## Evaluation of a single entry

Suppose \(R\) is any normalized value at \(s_0\), sections at the source
extend to flat families, and \(G=QK\) at the target. The two results
below are in the namespace `SameLeviFamily.IsNormalizedValue`.

* `specialize` gives \(R_{Q\mid P}=r(s_0)^{-1}J(s_0)\) if this pair
  satisfies `RegularQuotientAt`. Its holomorphic representative agrees
  with the quotient on a set accumulating at \(s_0\). The lemma
  `HolomorphicEntryAt.eq_of_frequently` identifies the two values by
  testing flat extensions on \(K\).
* `smul_eq` gives \(r(s_0)R_{Q\mid P}=J(s_0)\) when \(J\) is holomorphic,
  \(r\) is analytic at \(s_0\), and the nonzero locus of \(r\) is dense
  in parameter space. Multiply the representative by \(r\). Its open
  set of agreement with the quotient meets the nonzero locus arbitrarily
  close to \(s_0\), so cancellation there and the same test give the
  equality. At a zero of \(r\) this implies vanishing of \(J(s_0)\)
  and leaves the normalized value to be determined by continuation.
