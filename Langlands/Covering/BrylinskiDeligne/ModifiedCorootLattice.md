# The modified coroot lattice of a split pinning

Let \(p\) be a split pinning over a field \(F\), with cocharacter lattice \(Y\).
Let \(Q\) be a Weyl-invariant integral quadratic form on \(Y\) and \(n\) a
positive natural number. The congruence lattice \(Y_{Q,n}\) consists of the
\(y\in Y\) such that \(B_Q(y,z)\in n\mathbb Z\) for every \(z\in Y\), where
\(B_Q\) is the polarization of \(Q\).

For each root \(\alpha\), `modifiedCorootScale Q n` converts the scale
\(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\) from `Dual.corootScale` to a natural
number. The coercion back to the integer scale is `modifiedCorootScale_cast`.
Weyl invariance gives invariance under the individual coroot reflections
(`WeylInvariantQuadraticForm.form_coreflection`). This supplies the hypothesis
of `Dual.modifiedCoroot` used in `modifiedCoroot Q n`. The element belongs to
\(Y_{Q,n}\) and its image in \(Y\) is \(n_\alpha\alpha^\vee\)
(`coe_modifiedCoroot`).

`modifiedCorootLattice Q n` is \(Y^{\mathrm{sc}}_{Q,n}\), defined as the span
in \(Y_{Q,n}\) of the modified coroots of all roots. The published modified
root datum has the same root indices as the original and uses the same
simple indices. Its coroot span theorem
`Dual.modifiedRootDatum_coroot_mem_span` gives
`modifiedCorootLattice_eq_span_simple`, identifying the span with that of
the modified simple coroots. The theorem
`Dual.modifiedRootDatum_linearIndepOn_coroot` gives their linear
independence. `modifiedSimpleCorootBasis` transports the basis of their
span across the span equality. Its vectors map to the modified simple
coroots in \(Y_{Q,n}\) by `coe_modifiedSimpleCorootBasis`.

The scales, modified coroots and their span follow Gan–Gao,
*The Langlands–Weissman program for Brylinski–Deligne extensions*,
Astérisque 398 (2018), §5.1, pp. 212–213.
The source ID is `gan-gao-2018-langlands-weissman-program` and the retained
PDF has SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
