# Infinity-to-zero local Fourier vanishing from the finite-target inputs

`LocalFourierInfinityZeroVanishingInputsStatement` is the implication from
`FourierFiniteVanishingCyclesStatement` and `FourierLocalRankStatement` to
`LocalFourierInfinityZeroVanishingStatement`. That statement asserts
\(\mathcal F^{(\infty,0')}_\psi(V)=0\) for a lisse input \(V\) at \(\infty\)
whose slope support lies in \([1,\infty)\), and the exchanged vanishing
\(\mathcal F^{(\infty',0)}_\psi(V)=0\) for a lisse input at \(\infty'\) with
the same bound, for nontrivial \(\psi\). This is Laumon (1987), (2.5.4),
printed p. 167, for these two phases. The two premises are Laumon's Proposition (2.3.2.1),
printed pp. 159–160, and Proposition (2.3.1.1), printed pp. 158–159.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`localFourierInfinityZeroVanishing_of_inputs` proves the implication. It
contains no new argument; it composes three results of the Library:

- `fourierFiniteCycleRank_of_inputs` turns the two premises into
  `FourierFiniteCycleRankStatement`, the rank formulas of Corollaire
  (2.3.2.3), printed p. 160, for the vanishing cycles at the finite target
  points;
- `localFourierInfinityZeroStalkComparison` proves
  `LocalFourierInfinityZeroStalkComparisonStatement`, the stalk form of
  Lemme (2.4.2.1)(ii), printed p. 162, which identifies the degree \(-1\)
  finite-origin chart stalk of \(j_!F[1]\) with the degree-one stalk that
  defines the local transform;
- `localFourierInfinityZeroVanishingReduction` derives both directions of
  `LocalFourierInfinityZeroVanishingStatement` from these two statements.

This file proves the implication and does not prove either premise.
