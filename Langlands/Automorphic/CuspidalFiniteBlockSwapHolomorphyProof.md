# Proof of holomorphy of normalized cuspidal block swaps at finite places

`Langlands.Automorphic.cuspidalFiniteBlockSwapHolomorphy` proves
`CuspidalFiniteBlockSwapHolomorphyStatement`. It applies
`cuspidalUnitaryLocalGenericity` and `cuspidalUnitaryLocalUnitarity` to the
two actual finite-place components. Then `Classification.unitaryGenericExhaustion`
gives an isomorphism from each component to a twisted normalized product of
irreducible unitarizable square-integrable factors. Every real shift \(s_{i,j}\)
in these products satisfies \(|s_{i,j}|<1/2\).

The proof takes \(\epsilon\) to be the minimum of \(1\) and the finitely many
positive numbers \(1-2|s_{i,j}|\). The real difference of the two coarse
parameters \(z/2\) and \(-z/2\) is \(\operatorname{Re}z\).
On \(\operatorname{Re}z>-\epsilon\), `refinedParameter_neg_one_lt` uses
the shift bounds to put every ordered refined real difference above \(-1\).
For factors in the same original block the coarse parameters cancel, leaving
the difference of two shifts. For factors in distinct blocks the real difference
is at least \(\operatorname{Re}z-1+\epsilon\), which is strictly greater than
\(-1\).

`squareIntegrableRefinement_holomorphic_ne_zero` applies the square-integrable
holomorphy and nonvanishing result using `NormalizedCocycleStatement` and
`TemperedHolomorphyStatement`. It uses `refinedIntertwiningAtPoint` to obtain
holomorphy for the original two-block operator and transport the nonvanishing
to every one of its normalized values.

## Sources

- Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1
  (1)–(2), printed pp. 607–609, gives the cocycle and tempered holomorphy
  inputs. Proposition I.10 and its proof, printed pp. 639–640, give the
  half-plane conclusion. The opening of §I.11, printed p. 640, records
  the generic case, and the refinement comparison is used on p. 641.
- Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)* (1986),
  Theorem A(ii), printed p. 338, and Theorem D(ii), printed pp. 338–339,
  provide the classification input. Henniart, *Une preuve simple des
  conjectures de Langlands pour GL(n) sur un corps p-adique* (2000),
  Appendix A.2, printed p. 453, gives the strict exponent bound for
  finite-place components of cuspidal representations.
- Shalika, *The multiplicity one theorem for GL(n)* (1974), §4,
  Theorem 4.5, printed p. 186, and §5, Theorem 5.9, printed p. 188,
  give the Whittaker factorization and cuspidal Fourier expansion
  underlying the local genericity input. `shalika-1974-multiplicity-one`.
