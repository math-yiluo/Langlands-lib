# Induced centres after unramified base change

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedBaseChangeInducedCenter`
and does not prove it.

## Statement

Let `M : RationalBorelModel k B` be a rational Borel model of an unramified connected reductive
group \(G\) over the nonarchimedean local field \(k\) (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)). Suppose `M` has
induced centre. Let \(E\) be an intermediate field of the separable closure of \(k\) that is
finite and arithmetically unramified over \(k\) and carries a nonarchimedean local field
structure, and let `ME : RationalBorelModel E BE` be a rational Borel model whose field group
and Borel subgroup are isomorphic to the base changes of `M.group` and `M.borel` along
\(k\to E\), compatibly with the Borel inclusion. Then `ME` has induced centre.

The hypotheses are those of the base-change clause of
`InducedCenterUnitaryPrincipalSeriesIrreducible`; the conclusion uses only the isomorphism of
field groups.

## Mathematical origin

This is a derived statement. The formation of the scheme-theoretic centre of a smooth connected
affine group commutes with field extension, so the centre of \(G_E\) is \(Z_E\), where \(Z\) is
the centre of \(G\). If \(Z\cong\prod_i\operatorname{Res}_{k_i/k}\mathbb G_m\) with \(k_i/k\)
finite separable, then \(Z_E\cong\prod_i\operatorname{Res}_{k_i\otimes_k E/E}\mathbb G_m\), and
each \(k_i\otimes_k E\) is a finite product of finite separable field extensions of \(E\); so
\(Z_E\) is again an induced torus. Equivalently, the character module of \(Z\) is a permutation
module for the absolute Galois group of \(k\), and its restriction to the open subgroup fixing
\(E\) is still a permutation module.
