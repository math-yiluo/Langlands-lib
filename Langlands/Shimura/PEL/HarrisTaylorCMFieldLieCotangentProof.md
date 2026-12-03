# Rank of the Rosati-symmetric cotangent quotient at a Harris field point

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmFieldLieCotangentRank`
proves `CMFieldLieCotangentRankStatement`. For every field point
\(\beta:\operatorname{Spec}\kappa\to\operatorname{Spec} F\), the
Rosati-symmetric quotient of the tensor square of the actual Lie
covectors has dimension \(n-1\) over \(\kappa\) under the normalized
Harris determinant and dimension condition.

## Trace on the actual Lie covectors

The centre \(F\) is CM by `IsCMField.ofCMExtension`, since \(F\)
is totally complex and quadratic over the totally real field \(E\).
`Spec.map_surjective` writes \(\beta\) as the spectrum map of a field
homomorphism \(f:F\to\kappa\), which gives characteristic zero and
the central scalar embedding for the calculation. The determinant
conjunct supplies the trace identity on the actual finite Lie chart
on the top open via
`harrisTaylorCMRationalLieDeterminantCondition_centralTrace`.
The proof transports this chart basis along `ΓSpecIso` to a
\(\kappa\)-basis of `FieldLie κ B`. The action matrices then differ
by the coefficient isomorphism, and naturality of `ΓSpecIso`
identifies the prescribed trace section with the scalar
\(f(\mathrm{lieTraceValue}(L,F,n,a))\) for \(a\in F\).

Pullback on Lie covectors is the transpose of the actual Lie action.
Transposition preserves trace and reverses multiplication, so
`covectorRingAction` uses the opposite algebra \(A^{\mathrm{op}}\).
This algebra is central simple of the same dimension \(n^2\).
The involution of the Harris datum, used by `auxiliaryStarRing`,
restricts to complex conjugation on the centre by `onCenter`.

## Rank of the quotient

`finrank_cotangent_of_harris_trace` computes the dimension of
the quotient for the opposite action directly over \(\kappa\).
The contributing projectors have dimensions \(n\) and \(n(n-1)\),
and their balanced cross term has dimension \(n-1\).
Reindexing the balance generators by `op` and `unop` identifies
their spans for the opposite action and for `cmLieCovectorAction`.
The symmetry generators coincide, so `Submodule.quotEquivOfEq`
transfers the dimension to the quotient of the target statement.

## Sources

- Kai-Wen Lan, *Arithmetic compactifications of PEL-type Shimura
  varieties*, thesis revision of 14 March 2021, equation (2.2.4.11)
  and Corollaries 2.2.4.10 and 2.2.4.12, printed pp. 159–160
  (PDF pp. 187–188), `lan-2008-pel-thesis-revision-2021`.
  The equation uses the polarization in the symmetry relation.
  The rank calculation expresses the quotient on a single tensor square.
  [Revised thesis](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf)
- Michael Harris and Richard Taylor, *The Geometry and Cohomology
  of Some Simple Shimura Varieties* (2001), §I.7, printed p. 53
  (PDF p. 61), and §III.1, Lemma III.1.2(3), printed p. 90
  (PDF p. 98), `harris-taylor-2001-geometry-cohomology-simple-shimura`.
  These give the signatures and central trace used in the computation.
