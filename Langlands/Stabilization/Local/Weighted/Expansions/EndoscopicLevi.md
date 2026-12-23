# The intermediate Levi in the endoscopic germ expansion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.9, pp. 295–296, regroup the terms of the smaller stable expansions by
an intermediate Levi and then by an elliptic datum there. `EndoscopicLevi`
records the linear maps used in this regrouping, with Haar coordinates fixed.
It uses the nonidentity formula of II.3.8 for the coefficient row `R`.

For a given Levi, `π` sends an ambient parameter `t` to `some i` if it gives
the elliptic intermediate parameter `i`. The value `none` contributes zero.
`projection` supplies these maps to `LeviProjection` together with the two
centre indices, computed on the respective matrix data. `index_ne` expresses
finiteness of the intermediate index in the relative-index convention. The
ambient parameters, the row and the projection between their index sets
are supplied by the geometric setting.

`EndoscopicRow.induce` takes a class of stable distributions on the source
fibre and induces to the intermediate target by duality with `R.r' i`.
The result belongs to the specified subspace `V i` by `induced`. Evaluating
`P i t` on it at the transferred test gives `v i t f`. `stableSum` pairs this
functional with every smaller stable coefficient in the row of `i` when
`π t = some i`. Values of `P i t` away from this fibre do not enter the sum.

`individual i` sums over that same fibre with the weight of the intermediate
datum in the ambient one. The coefficient is the intermediate centre index
divided by the ambient centre index, and zero for nonelliptic ambient data.
`Factors` is the kernel inclusion expressing the vanishing of II.1.15 for the
family `V`. Under this condition `endoscopicIntegral` on transferred inputs
agrees with the sum of the individual integrals. `w f` applies this map to the
ordinary induced distribution and evaluates at `f`. The extension to arbitrary
distributions is auxiliary. The compatibility with restriction in `R.square`
allows the coefficient calculation to use only the transfer image.
