# The algebraic coefficient trace on the Harris split diagonal torus

The algebraic coefficient character in Kottwitz's regular elliptic
calculation is the trace of the coefficient action at the real point.
`harrisCoefficientTrace_stable` proves its invariance under stable conjugacy.
The complex coefficient action maps the complex conjugator to a unit in the
endomorphism ring of \(\mathbb C\otimes_L W\). The trace is invariant
under conjugation by that unit.

`harrisSplitDiagonalCoefficientTrace` evaluates the same action on the
inverse image of the diagonal matrices and common multiplier under the
complex splitting. `harrisEllipticCoefficientTrace` identifies this
evaluation with the coefficient trace at any stably conjugate real point.
The split coordinates of the diagonal point follow from
`scalarGroupSplitting_pointsMap_real`. The multiplier is constant on the
stable class by `multiplier_eq_of_isStablyConjugate`. Thus every diagonal
order representing the class gives the same coefficient trace.

The trace comparison is derived from the coefficient action and the split
matrix chart. It identifies the finite-dimensional trace on the right
side of the character identity used in the proof of Lemma 3.1, printed
page 659, of [Kottwitz, *On the \(\lambda\)-adic representations associated
to some simple Shimura varieties* (1992)](https://doi.org/10.1007/BF02100620).
