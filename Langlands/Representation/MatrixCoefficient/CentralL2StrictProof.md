# A locally constant central L² function with no open right stabilizer

`Langlands.Renard.CompactRepresentation.centralL2Strict` proves
[CentralL2StrictStatement](CentralL2StrictStatement.md). The example separates
pointwise local constancy from smoothness for the right regular action, even
among functions that are square integrable modulo the centre.

## The groups and measures

Let \(D\) be the infinite dihedral group and \(H\) the dihedral group of order
six. Give both groups the discrete topology and put \(G=D\times H^{\mathbb N}\)
with its product topology. The centres of both dihedral groups are trivial, so
the product and family formulas for centres give \(Z(G)=\{1\}\). The countable
power of the finite discrete group is compact and totally disconnected. Thus
\(G\) is locally compact, Hausdorff and totally disconnected. The description of
\(D\) as two copies of the integers gives countability, so \(G\) is second
countable as well.

The compact open slice \(\{1\}\times H^{\mathbb N}\) is invariant under
conjugation. `ModularCompactAverage.measure_preimage_conj` equates its Haar
mass with the modular character times that mass. The mass is finite and
positive, so cancellation gives triviality of the modular character.
`ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one` and
`Haar.centralQuotient_isMulRightInvariant` give right invariance of the
chosen Haar measures on \(G\) and \(Q=G/Z(G)\) respectively.

## Square integrability on the quotient

For any bijection \(e:D\simeq\mathbb N\), `CentralL2Strict.test` is the function

\[
 f(d,k)=2^{-e(d)}\mathbf 1_{\{k(e(d))=1\}}.
\]

The trivial centre gives covariance for the trivial character. At any point
we can fix the discrete coordinate \(d\) and the single value \(k(e(d))\) on
an open neighbourhood. This proves local constancy.

Let \(S_d\) be the image of \(\{d\}\times H^{\mathbb N}\) in \(Q\). The sets
\(S_d\) cover \(Q\). Each is compact, and left translation by the class of
\((d,1)\) carries \(S_1\) onto \(S_d\). Thus for any Borel Haar measure \(\mu\)
on \(Q\), `fibre_mass` gives \(\mu(S_d)=\mu(S_1)\) as real numbers. The
descended norm \(Nf\) is continuous. Its square is integrable on each compact
fibre and satisfies

\[
 \int_{S_d} (Nf)^2\,d\mu\le 4^{-e(d)}\mu(S_1).
\]

The right side is summable by injectivity of \(e\) and convergence of the
geometric series. `test_memLp` uses
`integrableOn_iUnion_of_summable_integral_norm` for the countable cover and
`memLp_two_iff_integrable_sq` to obtain the required quotient L² condition.

## Failure of smoothness

Let \(u_n\) equal the identity except for a reflection in coordinate \(n\) of
the compact factor. The sequence tends to the identity since each fixed
coordinate eventually equals the identity. Every open subgroup contains some
\(u_n\). For \(x_n=(e^{-1}(n),1)\) we have \(f(x_n)=2^{-n}\) and
\(f(x_nu_n)=0\). Hence no open subgroup fixes the whole function.

Apply [centralL2Comparison](CentralL2ComparisonProof.md) to this group,
character and quotient measure. The stabilizer criterion excludes \(f\) from
the image of `centralL2ToLocallyConstant`. If the descended norm of its
difference from a smooth representative vanished almost everywhere, the two
images under the comparison map \(T\) would coincide. Injectivity would then
give equality of the original functions, contradicting that exclusion.

The same comparison shows that \(Tf\) is nonsmooth for the completed action
and that every smooth vector in the completion is in the image of \(T\).
Consequently the smooth vectors form a proper submodule of that image.

## Source and scope

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
II.1.2 defines local constancy and II.3.5 introduces uniform right invariance
separately (printed pp. 30 and 45, PDF pp. 36 and 51). Chapter IV opens in the
general setting of totally disconnected groups (printed p. 87, PDF p. 93).
IV.2.2 requires smoothness in the chapter's definition of a unitary
representation (printed p. 97, PDF p. 103).

This example is a derived counterexample to the literal reading of the
IV.3.1 Remark (printed p. 99, PDF p. 105). The obstruction already occurs on
the space of locally constant functions in the Definition. The smooth
right-regular subspace satisfies the corrected Remark by
[centralL2SmoothVectors](CentralL2SmoothVectorsProof.md).
