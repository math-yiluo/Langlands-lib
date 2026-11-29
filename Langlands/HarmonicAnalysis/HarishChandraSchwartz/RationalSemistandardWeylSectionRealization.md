# Realization of the actual Weyl comparison on smooth orbit sections

Fix a certified actual comparison `U` of the base inducing object and a
linear equivalence `eW` from the target dynamic compact fiber of the
conjugated base object to the target intrinsic compact picture. The premise
`hW` says that `eW` reads the target charts: for every target coordinate
`z` and every vector `Y` of the target dynamic fiber at the conjugate of the
shifted parameter, the following two vectors agree.

- The intrinsic compact picture of the target fiber identification of the
  target twist transport of `Y`, after the identity-vector inducing
  equivalence `conjugateParameterInducingEquiv`.
- `eW` applied to the target dynamic chart of `Y`.

Under `hW`, `actualFamily_compactFibers` proves the fiberwise chart identity
for an actual family `T`. On the literal fiber of the source parameter
`(c).symm z`, the inverse of `eW` after the target compact picture equals
the base compact comparison at the dynamic source parameter `zS z`, applied
in the constant source chart `sourceChartEquiv`. The proof proceeds in four
steps.

1. `actualFamily_certified` identifies `T` at the twisted representative
   with the comparison at one of a certified family.
2. `comparisonAtOne_twist` factors that comparison through the base family
   at the shifted parameter, with the source and target twist transports.
3. `hW` and cancellation of `eW` turn the target side into the target
   dynamic chart.
4. `baseCompactComparison_sourceChartEquiv` identifies the result with the
   base compact comparison in the source chart.

`exists_realizes_of_targetChart` passes this identity to
`exists_realizes_of_dynamicCompactFibers`, with the source chart
`sourceChartEquiv` and the target chart `eW.symm`. Given inducing
naturality, this yields a linear equivalence of smooth orbit sections that
realizes `T`.

This construction applies the normalized comparison of Waldspurger,
*La formule de Plancherel pour les groupes p-adiques*, V.3.1–2 (p. 295), in
the fixed compact realizations of IV.1 (pp. 275–278), to the smooth orbit
sections defined in VI.1 (pp. 295–296). Waldspurger relates sections on
associate orbits by this comparison in VI.3 (p. 306). In the Lean proof, the image sections are
smooth because `exists_realizes_of_dynamicCompactFibers` uses that the base
compact comparison preserves finite smooth families in the fixed charts.
