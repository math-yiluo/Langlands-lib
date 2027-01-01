# Trace identities for matching lifted tests

`PacketTable.GLComparison.deepLifts` proves
[`DeepLiftsStatement`](LocalPrincipalLifts.md) by applying
`deepLifts_of_translate` to
[`Jacquet.deepTranslate`](../../Representation/Jacquet/DeepTranslateProof.md)
in the ordinary and twisted universes. Assuming `A.Presents` and
`A.DeepMatching`, it constructs one family of matching ambient tests
with the two eventual trace identities of
[`A.DeepLifts`](LocalPrincipalJacquet.md). The tests are common to all
ordinary irreducible representations. The depth bound for the ordinary
trace may depend on the representation.

## Ordinary trace

`PrincipalCuts.Ordinary.eventual_theta` restricts the admissible
representation to the open identity subgroup, preserving admissibility.
For the surjection \(q\) given by `Jacquet.Localization.mk` at the
trivial character, `Localization.ker_mk` and
`Localization.relations_one` identify the kernel with the coinvariant
relations for the radical. The normalized Levi action on the class of
\(v\) is
\[
 \sigma(m)q(v)=\delta_P(m)^{-1/2}q(\rho(m)v).
\]
This is the definitional equality `normalizedJacquetFunctor_obj_apply`,
with `Ordinary.weight` providing the scalar. Both endomorphisms in the
trace formula are identities. `Tempered.cosetRestriction`
at the identity compares the trace on the subgroup with the ambient
character of the extension by zero. The subgroup Haar measure here is
the comap of the ambient measure along the inclusion. The Levi measure
is \(P.\mu\).

## Twisted trace

`eventual_input` transports the Haar measure to the matrix group using
`Y.target.symm`. For the block shape \(S\) of the cut \(s\), the
surjection \(q=S.\mathrm{jacquetMk}\) has kernel the relations of the
actual unipotent subgroup. Indeed, `jacquetModuleEquiv_mk` identifies
its classes with those of the ordinary coinvariant quotient, and the
equivalence is injective.
`normalizedJacquet_mk_eq_inv_halfModulus` supplies equivariance with the
inverse half modulus evaluated through the Levi chart \(P.e\).

In `single_mk`, the equality \(\mathrm{reflect}(s)=s\) ensures that
projecting the vector supported at \(s\) onto the reflected component
recovers its value \(q(v)\). The coefficient map then sends this class
to \(q(Tv)\). Thus the unsigned diagonal block `Y.jacquetOperator s`
is the endomorphism required on the quotient. Pulling the lifted test
back along `Y.target` cancels the pullback along `Y.target.symm` in
`CutLevi.Level.lift`, giving exactly the test for the transported measure.

## Simultaneous matching

For each matching family of Levi tests, choose the levels and scalars
from `A.DeepMatching`. Use the twisted lift as the ambient input. On the
ordinary side extend by zero the test
\[
 \sum_{b\in\mathrm{weyl}(G,s)}\chi_b^n C_b.\mathrm{lift}(n).
\]
Its restriction recovers this sum, so the eventual row identities give
ambient matching by `A.Presents`. For each ordinary irreducible,
`eventually_all` intersects the eventual trace identities over the finite
subtype of Weyl labels. Linearity of extension by zero and of the character evaluates
the sum term by term. `Finset.sum_attach` returns the sum over the
original labels. The central elements outside this finite set are set
to one and never enter the sum. An empty label set gives the zero test.

## Source of the comparison

The central translation argument comes from B. Xu, *On the cuspidal
support of discrete series for p-adic quasisplit Sp(N) and SO(N)*,
Appendix C, `1504.08364.tex` lines 2711–2769
(`xu-cuspidal-support-1504-08364-tex`, SHA-256
`9e70818be55e484d4f59d1a6f0b5868508b31c7e43c516f087b4669e50866ed6`).
Xu compares character values in the contracting region. Here compact
averages give the trace comparison on integrated tests, with the inverse
half modulus built into each lift. The sum over Levi embeddings comes
from the Jacquet comparison in Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–947,
(A.2) (`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
