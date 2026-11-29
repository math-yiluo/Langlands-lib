# Proof of square integrability for descending classical cuspidal forms

The theorem `groupSchemePositiveCuspidalFormMemLp` proves
`GroupSchemePositiveCuspidalFormMemLpStatement`: a continuous function
\(f\) on the positive rational quotient \(Q = A_iG(F)\backslash G(\mathbb A_F)\)
whose pullback is an original classical cusp form is bounded and lies in
`MemLp` with exponent \(2\) for `positiveRationalQuotientHaarMeasure`.

## The cusp form and its properties

Membership in `positiveCuspidalFormSubrepresentation`, unfolded by
`mem_positiveCuspidalFormSubrepresentation`, gives a cusp form \(\varphi\) in
`AdelicCuspidalForms` whose continuous image equals the pullback of \(f\)
along the quotient map. Write \(\psi\) for the evaluation of \(\varphi\) as a
function on \(G(\mathbb A_F)\); then \(\psi = f \circ \mathrm{mk}\), where
\(\mathrm{mk}\) is the quotient map by `positiveRationalSubgroup`.

- `isAutomorphicFunctionOn_evaluate_iff`, applied to the automorphic-form
  membership of \(\varphi\), shows that \(\psi\) satisfies
  `IsAutomorphicFunctionOn` for `rationalSubgroup` and the given maximal
  compact subgroup. In particular \(\psi\) is continuous and invariant under
  left translation by \(G(F)\).
- `hasZeroProperParabolicConstantTerms_of_normalized`, applied to the
  normalized cuspidality of \(\varphi\), shows that the constant term of
  \(\psi\) along the unipotent radical of every proper parabolic subgroup
  vanishes at every point.

## The bound

`exists_rationalRepresentatives_cuspForm_rapidDecay` applies to \(\psi\). It
gives a set \(S \subseteq G(\mathbb A_F)\) such that every point \(x\) of the
norm-one subgroup has a rational translate \(\gamma x \in S\), and for every
\(m\) a constant \(C\) with \(\|\psi(y)\|\,H(y)^m \le C\) on \(S\), where
\(H\) is the adelic height of the matrix representation. The case \(m = 0\)
gives \(\|\psi(y)\| \le C\) for \(y \in S\).

Let \(E\) be `positiveQuotientMeasurableEquiv`, the measurable equivalence
from `NormOneRationalQuotient` onto \(Q\) induced by the inclusion of the
norm-one subgroup. For a norm-one point \(x\), the restriction
`normOneRationalRestriction` of \(\psi\) takes the value \(\psi(x)\) at the
class of \(x\) (`normOneRationalRestriction_mk`), and this class is sent by
\(E\) to the class of \(x\) in \(Q\). Hence
`normOneRationalRestriction ψ = f ∘ E`.

Every point of \(Q\) is \(E\) of the class of a norm-one point \(x\). With
\(\gamma x \in S\) as above, rational invariance gives
\(\|f(E[x])\| = \|\psi(x)\| = \|\psi(\gamma x)\| \le C\). The bound
\(B = \max(0, C)\) is therefore nonnegative and bounds \(f\) everywhere.

## Square integrability

`memLp_normOneRationalRestriction` takes the covering property of \(S\), the
continuity and rational invariance of \(\psi\), and the bound on \(S\). It
uses the finiteness of `normOneRationalQuotientHaarMeasure` for a connected
reductive group and gives `MemLp (normOneRationalRestriction ψ) 2` for that
measure. Since `normOneRationalRestriction ψ ∘ E.symm = f`, composing with
`measurePreserving_positiveQuotient_symm`, which states that \(E^{-1}\)
carries `positiveRationalQuotientHaarMeasure` to
`normOneRationalQuotientHaarMeasure`, gives `MemLp f 2` for the original
positive quotient measure.

## Correspondence with the source

Getz–Hahn begin the proof of Theorem 9.7.3 by deducing square integrability
of cuspidal automorphic forms from their boundedness, which they obtain from
the rapid decay of Theorem 9.7.1, and from the finite volume of \([G]\). The
proof above follows the same deduction. The boundedness comes from the decay
estimate on a set of rational representatives of the norm-one subgroup,
taken at height power zero, and the finite volume is that of the norm-one
quotient, transported to \(Q\) by the measure-preserving comparison of
§2.6, (2.22).

## Sources

- `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  Theorem 9.7.1, printed p. 264 (PDF p. 276), and the first paragraph of the
  proof of Theorem 9.7.3, printed p. 265 (PDF p. 277). Section 2.6,
  (2.19)–(2.22), printed pp. 68–69 (PDF pp. 85–86), for the quotient, and
  Theorem 2.6.3, printed p. 69 (PDF p. 86), for the finite volume of the
  norm-one quotient.
