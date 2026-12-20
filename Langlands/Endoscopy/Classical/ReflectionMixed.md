# Mixed parameter and monodromy

`flatten` reads a rectangular matrix in the order of `finProdFinEquiv`.
`flatten_tensor` expands two matrix products as a sum over pairs. It
identifies $P\mapsto XPY^t$ with the Kronecker product in
`Parameter.tensorMatrix`. Applying this to $Y^{-t}$ gives
`flatten_mixed` for the whole Langlands group, including the Deligne
factor at a finite place. The resulting `mixedL X Y` is exactly
`tensorL X (dualL Y)`. This argument also works in dimension zero.

The derivative of the Deligne root subgroup is

$$
 P\longmapsto N_XP-PN_Y.
$$

`flatten_monodromy` derives this identity by the tensor product rule and
the negative transpose formula for duals. Twisting the two parameters by
Weil characters $\chi,\xi$ multiplies the rectangular action by
$\chi\xi^{-1}$ and leaves monodromy unchanged. This accounts for the
inverse twist of a residual summand.

## Common closure

`Tower.base` is the Weil subgroup of the base extension. For a finite
extension $E$, `Tower.sub` is the Weil subgroup of $E$ inside that group,
and `Tower.langlands` is its preimage under the first projection from the
product with Deligne $\mathrm{SL}_2$. `Tower.project` rebrackets this
preimage into the parameter domain over $E$ without changing either
coordinate. The known Weil subgroup index and surjectivity of the
projection give index $[E:F]$ for both subgroups and hence a representative
outside the subgroup in the quadratic case.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26, §2.2 pp. 39–40 and §6.5.1 Step 3 (formula for $c(s)$).
The coordinate and derivative proofs derive the mixed parameter from the
rectangular action in `ReflectionInduction`, independently of the comparison
of gamma factors.
