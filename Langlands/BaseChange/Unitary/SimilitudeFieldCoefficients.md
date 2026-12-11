# Coefficients of a unitary similitude model in the quadratic field case

A `SimilitudeModel S n` writes a unitary similitude group in matrix coordinates over a
product \(M=\prod_{w\in W}B_w\) of local fields, with an involution \(w\mapsto\bar w\) of
the index set, conjugations \(c_w:B_{\bar w}\to B_w\), the coefficient conjugation
\(x\mapsto(c_w(x_{\bar w}))_w\) of \(M\) (`coefficientConjugation`), and scalars
\(S\to M\) whose image is the fixed algebra of the conjugation. Over a field \(S=F\),
either \(M\cong F\times F\) with the conjugation exchanging the factors
(`nonempty_splitCoefficients_iff` of `Langlands.BaseChange.Unitary.SimilitudeSplitCoefficients`),
or \(M\) is a field. This file treats the second case. Then \(M\) is the unramified
quadratic extension \(E\) of \(F\) and the conjugation is its Galois involution. In the
local setting of R. E. Kottwitz, *Base change for unit elements of Hecke algebras*,
Compositio Math. 60 (1986), §1, printed pp. 240–244
(`kottwitz-1986-base-change-unit-elements`), \(E\) is realized inside the completion
\(\breve F\) of the maximal unramified extension of \(F\), with the conjugation given
by Frobenius.

Notation: \(\breve{\mathcal O}\) is `Integers F`, \(\breve F\) its fraction field,
\(\mathrm{Fr}\) arithmetic Frobenius on \(\breve F\) (`fractionArithmeticFrobenius F`), and
`completedBaseFieldMap F` is the Frobenius-fixed embedding \(F\to\breve F\) extending the
canonical map of integers (`Langlands.BaseChange.Unitary.CompletedBaseField`).

## Statements

For a `SimilitudeModel S n` \(C\) over a field \(S\):

- `exists_fixedIndex_of_isField`: if \(M\) is a field, there is an index \(w_0\) with
  \(\bar w_0=w_0\) and every index equal to \(w_0\).
- `fixedConj_apply_eval`: for an index \(w_0\) with \(\bar w_0=w_0\) and \(y\in M\), the
  conjugation of \(B_{w_0}\) at the fixed index (`fixedConj`) sends \(y_{w_0}\) to the
  \(w_0\)-component of the coefficient conjugate of \(y\).
- `eq_of_eval_eq`: if every index equals \(w_0\), two elements of \(M\) with the same
  \(w_0\)-component are equal.
- `mem_fixedField_iff`: if moreover \(\bar w_0=w_0\), an element \(z\in B_{w_0}\) is fixed
  by the conjugation at \(w_0\) if and only if it is the \(w_0\)-component of a scalar.

For \(C\) over a nonarchimedean local field \(F\) of characteristic zero:

- `discreteValuation_scalar`: if \(w_0\) is the only index and \(\bar w_0=w_0\), the
  normalized discrete valuation of \(B_{w_0}\) at the \(w_0\)-component of the scalar
  \(x\) equals the normalized discrete valuation of \(x\) in \(F\).
- `exists_fieldCoefficientEmbedding`: assume \(\breve{\mathcal O}\) is a domain and a
  discrete valuation ring (which `fixedPoints_arithmeticFrobenius_pow` provides). If \(M\)
  is a field, there is a ring homomorphism \(\iota:M\to\breve F\) such that
  1. \(\iota\) on the scalar \(s\in F\) is `completedBaseFieldMap F s`;
  2. \(\mathrm{Fr}(\iota(x))=\iota(\bar x)\), where \(\bar x\) is the coefficient conjugate;
  3. \(\iota(x)\) lies in \(\breve{\mathcal O}\) if and only if every component of \(x\) is
     integral;
  4. \(\iota\) is a topological embedding for the topology `frobeniusCompletionTopology F`
     on \(\breve F\);
  5. the fixed points of \(\mathrm{Fr}^2\) in \(\breve F\) are exactly the image of \(\iota\).

## Proofs

`exists_fixedIndex_of_isField`: \(W\) is nonempty because a field has two distinct
elements. If \(\bar w_0\ne w_0\), `splitCoefficients` gives split coordinates, which
`nonempty_splitCoefficients_iff` excludes for a field. Every index \(k\) is \(w_0\) or
\(\bar w_0\) by `eq_or_eq_bar`.

`fixedConj_apply_eval` unfolds `fixedConj` as the cast along \(\bar w_0=w_0\) followed by
\(c_{w_0}\), and a cast between components of the same family is evaluation at the other
index. `eq_of_eval_eq` is extensionality after rewriting each index to \(w_0\).
`mem_fixedField_iff` applies the scalar clause `fixedCoefficients` of the model to the
element of \(M\) with \(w_0\)-component \(z\) (`Pi.single`), using the two previous
statements to pass between \(M\) and \(B_{w_0}\).

`discreteValuation_scalar`: let \(s_0:F\to B_{w_0}\) be the \(w_0\)-component of the
scalars, a continuous field homomorphism. It preserves integers by
`map_mem_integers_of_continuous`. It reflects them because integers are the elements whose
powers lie in a compact set (`HasCompactPowers.iff_mem_integers`): this property passes
from \(s_0(x)\) to the scalar of \(x\) in \(M\) (`HasCompactPowers.pi_iff`, all indices
being \(w_0\)), and from there to \(x\) since the scalars form a closed embedding. Hence the
pulled-back valuation \(v_{B_{w_0}}\circ s_0\) and \(v_F\) have the same elements of
valuation at most one and are equivalent (`Valuation.isEquiv_of_val_le_one`). The
pulled-back valuation is surjective onto \(\mathbb Z^{\mathrm m0}\)
because the unramified clause of the datum gives a uniformizer of \(B_{w_0}\) in the fixed
field, which is \(s_0(a)\) for some \(a\) by `mem_fixedField_iff`
(`discreteValuation_surjective_of_uniformizer`). Two equivalent surjective valuations to
\(\mathbb Z^{\mathrm m0}\) agree (`valuation_eq_of_isEquiv_of_surjective`).

`exists_fieldCoefficientEmbedding`: take the index \(w_0\) of
`exists_fixedIndex_of_isField` and make \(B_{w_0}\) an \(F\)-algebra through \(s_0\). The
corestriction of \(s_0\) is an isomorphism of \(F\) onto the fixed field of the
conjugation (`mem_fixedField_iff`), so \(B_{w_0}\) has degree \(2\) over \(F\) by the
unramified clause of the datum and `Algebra.finrank_eq_of_equiv_equiv`. With
`discreteValuation_scalar`, `exists_linearFrobeniusFieldEmbedding` of
`Langlands.BaseChange.Unitary.FrobeniusLinearEmbedding` gives an \(F\)-automorphism \(c\) of
\(B_{w_0}\) of which every \(F\)-automorphism is a power, and a Frobenius field embedding
\(T\) of degree \(2\) intertwining \(c\) with \(\mathrm{Fr}\) and equal to the canonical
map on integers of \(F\).

The conjugation at \(w_0\) fixes \(s_0(F)\), so it is an \(F\)-automorphism \(c_0=c^r\).
Since \(\mathrm{Fr}^2\) fixes the image of \(T\) and \(T\) is injective, \(c^2=1\). If
\(r\) were even, \(c_0\) would be the identity, every element of \(B_{w_0}\) would be a
scalar, and \(B_{w_0}\) would have degree at most \(1\) over \(F\)
(`LinearMap.finrank_range_le`), a contradiction; so \(c_0=c\).

Put \(\iota(x)=T(x_{w_0})\). Clause 1 is
`FrobeniusFieldEmbedding.fieldMap_algebraMap`; clause 2 combines `map_frobenius` of \(T\),
\(c=c_0\) and `fixedConj_apply_eval`; clause 3 is `mem_integers_iff` of \(T\), all indices
being \(w_0\); clause 4 composes the embedding \(T\) with the homeomorphism
\(M\cong B_{w_0}\) of a product over a one-point index set (`Homeomorph.piUnique`);
clause 5 is the fixed-field clause of \(T\), since evaluation at \(w_0\) is surjective.
