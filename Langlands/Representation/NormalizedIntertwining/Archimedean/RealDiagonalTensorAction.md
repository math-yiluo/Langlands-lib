# The normalized diagonal action on a pair tensor

For two real inducing blocks indexed by $p,q$, `realDiagonalTensorEquiv` identifies the compact-finite Levi coefficient tensored with a Harish-Chandra pair module $F$ with
$$
(π_p^{K\text{-fin}}\otimes π_q^{K\text{-fin}})\otimes F.
$$
`RealDiagonalTensorActionStatement` says that this identification intertwines the derivatives on diagonal matrix units from `RealInducedDiagonalAction` with `realDiagonalTensorAction`. This supplies an explicit diagonal model for the center image question in `RealDiagonalShiftReduction`.

The first two factors carry the ordinary complex matrix actions of their respective blocks. Their tensor action is twisted by the scalar
$$
\sum_j \operatorname{tr}(X_j)(s_j+\texttt{blockHalfExponent}(B.\mathrm{size},j)).
$$
The last factor carries the ambient action restricted along the block diagonal inclusion. The trace vanishes on commutators and its scalar action commutes with the pair action, so this prescription gives a Lie algebra representation.

The proof of `realDiagonalTensorAction_spec` uses `blockMatrixInclusion_basis` and the entry formula for the inclusion to identify the component of a matrix unit with the complexification of its real diagonal block. This gives both the individual block actions and the trace shift in `pair_derivative` from `RealInducedBlockTranslation`. The same matrix unit acts on the last factor through `realOrdinaryLieProduct`. The two terms in the derivative thus agree on every pure tensor. Additivity gives agreement on the full tensor space. No spectral assertion about the twisted action is assumed or proved here.
