# The constants of the regular-point weak expansion equal `1` at the factor-regular twists

This module proves `WeakExpansionRegularConstantsCFactorRegularStatement` (module
`RationalWeakExpansionRegularConstantsCFactorRegular`) as the theorem
`weakExpansionRegularConstantsCFactorRegular`. By definition the statement is
`WeakExpansionRegularConstantsOnStatement` for the predicate `cFactorRegularTwists`. At the
regular unitary twists `χ` at which both signed continued c-factors of every Weyl index are
regular, any constants `c_s` that expand the weak coefficient of every pure tensor along the
lower coefficients equal `1`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- Proof of Proposition V.1.1, printed pp. 289–292 (one-based PDF pp. 55–58). Assertion (1)
  gives the weak Jacquet decomposition along the Weyl indices. Formulas (3) and (4) give
  `γ(P, s, ω) = γ(G|M')⁻¹`, so the constants `γ(P, s, ω) γ(G|M')` in the expansion using the
  lower coefficients on p. 290 equal `1`.

Waldspurger proves (4) through asymptotics in `a ∈ A_{M'}`. The Lean proof compares the
intertwining integrals on their common convergence domain and continues the resulting identity
using rationality (Théorème IV.1.1, printed p. 278, one-based PDF p. 44). See
`RationalWeakExpansionAuxiliaryContinuation`.

## `weakExpansionRegularTestVectorDataOn_cFactorRegularTwists`

`WeakExpansionRegularTestVectorDataOnStatement` (module
`RationalWeakExpansionRegularTestVectorData`) holds for the predicate `cFactorRegularTwists`.

Proof. Introduce the premises:

- `π` square integrable modulo the split centre (`hsq`);
- `K` special (`hspec`), with the lifts of the Weyl indices in `K` (`hlift`);
- the common source normalization (`hN`);
- a regular unitary twist `χ` in `cFactorRegularTwists` (`hχ`, `hQ`);
- the extensions `C`, the basis `B` (`hB`) and a Weyl index `s`.

`lowerInducedLevi_family_of_regular` (module `RationalWeakExpansionLowerInducedLevi`) applies
`lowerInducedRegular` (module `RationalWeakExpansionLowerInducedRegularProof`). It gives that
each lower induced representation `τ_s` at `χ` is admissible and irreducible, with the split
component of `M'` acting by a unitary character. Then
`averageTestDualIdentity_of_cFactorRegularAt` (module
`RationalWeakExpansionAuxiliaryRegularIdentity`) gives the conclusion at `s`. It uses the
normalizer lift `R.normalizer s`, the lower package `PM s` and the extension `C s`. Its further
inputs are:

- the lift in `K` (`hlift s`);
- the lower half of the common normalization (`(hN s).lower`, `K' = K ∩ M'(F)`);
- the regularity of both signed factors of `s` at `χ` (`hQ s`).

## `weakExpansionRegularConstantsCFactorRegular`

The reduction `weakExpansionRegularConstantsOn_of_steps` (module
`RationalWeakExpansionRegularConstantsReduction`) derives
`WeakExpansionRegularConstantsOnStatement … Q` from two inputs for the same predicate `Q`:
`WeakJacquetRegularDecompositionOnStatement … Q` and `WeakExpansionRegularTestVectorOnStatement … Q`.
It is applied with `Q = cFactorRegularTwists …`.

- The decompositions are `weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary`
  (module `RationalWeakExpansionCFactorRegularTwists`). Its hypothesis, the ordinary length bound
  `WeakJacquetRegularOrdinaryLengthStatement`, is `weakJacquetRegularOrdinaryLength` (module
  `RationalWeakExpansionRegularOrdinaryLengthProof`).
- The test vectors are `weakExpansionRegularTestVectorOn_of_data` (module
  `RationalWeakExpansionRegularTestVectorData`) applied to
  `weakExpansionRegularTestVectorDataOn_cFactorRegularTwists`.
