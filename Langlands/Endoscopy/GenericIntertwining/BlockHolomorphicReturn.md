# Holomorphic return and the two Whittaker equations at zero

We work with the fixed lift and Whittaker functionals of AGIKMS v3 §1.7
and Theorem 1.8.1 for $p$-adic general linear blocks. The return in the
pulled back target and the analytic change of parameters below are derived
from that setup and the calculations of `BlockHolomorphicEntry`,
`BlockReturnInverse` and `BlockSignedReturn`.

`HolomorphicEntryAt.comp_parameter` pulls back a single holomorphic entry
through an analytic change of variables. For an input flat on the new
parameter space, extend its base value on the old space. The Iwasawa
decomposition on the source shows that this extension pulls back to the
original input, since both have the same compact restriction. Composing
the finite expansion with the parameter map gives the assertion.

For the pulled back parabolic `target_extensions` constructs flat extensions
by compact transport of the permuted standard sections. `toPermuted_eval`
identifies evaluation after return to the standard picture with the tensor
permutation and translation by the inverse Weyl lift. The lift is compact,
so `toPermuted` preserves flatness. `returnTarget` follows the change of
model for the inverse permutation by the identification of the final
blocks with the original ones. It too preserves flatness.

For irreducible tempered blocks `regularReturn_holomorphic` applies the
pullback lemma to the inverse permutation's corrected operator and passes
the expansion through these model changes. The result is holomorphic at
zero in all return parameters. For a nonzero inducing Whittaker functional
and the two associated Jacquet families, `regular_whittaker` gives
$$
 \Lambda'_0(D_0 f)=\Lambda_0(f),\qquad \Lambda_0(E_0 g)=\Lambda'_0(g),
$$
where $D_0$ and $E_0$ are `regularDirect` and `regularReturn` at zero and
$\Lambda'_0$ includes `toPermuted`. The first identity follows by the
standard-model calculation for `jacquetValue` and the second follows from
$D_0 E_0=1$. In the absence of matching the operators retain the shifted
ratio described in `BlockRegularCorrection`.
