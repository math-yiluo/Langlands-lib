# The constant-term exponent labels under right enveloping differentiation

The module `Langlands.Global.AdelicConstantTermProfileEnveloping` shows that applying an
element of the enveloping algebra on the right keeps the exponent labels and the degree
bound of a constant-term decomposition.

Let \(G\) be an affine group over a number field \(F\), locally of finite type and smooth
of relative dimension \(d\), with a differential commutator datum `hcalc` and a standard
parabolic family. Let \(U\) be the enveloping algebra of \(G(F_\infty)\)
(`AdelicEnvelopingAlgebra`). For an adelic smooth function \(f\)
(`IsAdelicSmoothFunction`) and \(a\in U\), write \(a\cdot f\) for
`adelicSliceOperatorValue hf (plotSmoothEnvelopingAction a)`: the right derivative by
\(a\) applied to every infinite slice of \(f\), evaluated at each adelic point.
Profiles `HasSplitOrbitProfile` are those of
`Langlands.Global.AdelicSplitProfileDerivative`.

## Statements

`HasSplitOrbitProfile.envelopingSliceOperator`. If \(f\) is adelic smooth and has a
split profile for the standard index \(R\), a finite frequency set \(E\) and degree
\(n\), then \(a\cdot f\) has a profile for the same \(R\), \(E\) and \(n\), for every
\(a\in U\).

`constantTerm_hasSplitOrbitProfile_enveloping`. Let \(R\le P\) be standard indices and
let \(f\) be adelic smooth and left invariant under \(U_P(\mathbb A)M_P(F)\)
(`parabolicQuotientSubgroup`). If the constant term \(f_R\) (`constantTerm`) has a
profile for \(R\), \(E\) and \(n\), then so does the constant term \((a\cdot f)_R\).

`exists_constantTerm_enveloping_decomposition`. Let \(R\le P\) and \(f\) be as above.
Let \(I\) be a finite type, \(\lambda_i\) complex character parameters of \(P_R\), and
\(v_i\) functions with `HasPolynomialOrbit` for \(R\), \(\lambda_i\) and degree \(n\) such
that \(f_R=\sum_i v_i\). Then for every \(a\in U\) there are functions \(v'_i\), with
polynomial orbits for the same \(\lambda_i\) and the same \(n\), such that
\((a\cdot f)_R=\sum_i v'_i\).

## Proof

Every \(a\in U\) is a finite linear combination of real direction words
(`exists_adelicDirectionalWordExpansion`). On a word, \(a\cdot f\) is the iterated
directional derivative of \(f\) (`plotSmoothEnvelopingAction_word_eval`), which keeps
the profile by `HasSplitOrbitProfile.adelicIteratedDirectionalValue`. Finite linear
combinations keep it as well (`hasSplitOrbitProfile_sum`).

For the constant term, \(f\) is regular on \(P\) at an open compact level of the finite
adeles. Its constant term along \(R\) is then adelic smooth
(`isRegularOn_derivative`, `constantTerm_continuous_and_invariant`) and invariant at the
same level. The theorem `constantTerm_envelopingAction` shows that the constant term
commutes with the right enveloping action on each infinite slice. So
\((a\cdot f)_R=a\cdot f_R\), and the first statement applies to \(f_R\).

For the decomposition, `hasSplitOrbitProfile_of_decomposition` turns
\(f_R=\sum_i v_i\) into a profile for the frequencies of the \(\lambda_i\). The second
statement transports it to \((a\cdot f)_R\), and
`HasSplitOrbitProfile.exists_decomposition_with_labels` recovers summands indexed by the
original labels. Labels with equal frequency share one summand, and the others receive
zero.

## Provenance

That constant terms commute with right differentiation and that the cuspidal exponents
of a constant term are unchanged by the action of the enveloping algebra is standard in
the theory of automorphic forms, [E. Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §2,
p. 311](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=320). The
statement with fixed labels, including repeated labels, is the form used in the
Library.
