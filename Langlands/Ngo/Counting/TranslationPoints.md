# Twisted geometric points as fixed points on the base change

`TranslationModel.twistEquiv` relates the two point equations used in the
geometric translation count. Let $G$ be a commutative group scheme acting
on $X$ over a finite field $k$ of order $q$. Write $\sigma$ for geometric
Frobenius on $\bar k$ and $\Phi$ for the base change to $\bar k$ of the
$q$-power Frobenius of $X$. For $p\in G(\bar k)$ the equivalence is
$$
 \{x\in X(\bar k)\mid p\cdot\sigma x=x\}
 \simeq
 \{z\in X_{\bar k}(\bar k)\mid \Phi(T_{p^{-1}}z)=z\}.
$$
It needs no finite type or separation hypotheses and makes no claim of
finiteness by itself.

The proof uses the point and Frobenius formulas in
`WeilConjectures.TraceFormula.BaseChange.Basic` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The underlying equivalence
`basePointEquiv` takes $x$ to the pair $\bar x=(x,\mathrm{id})$ in the
pullback. Projection to $X$ gives the inverse. To compute the translation
on this pair, `basePoint_translate` applies the pullback adjunction,
`SchemeAction.relativeTranslation_apply` and naturality of the action.
This yields $T_p\bar x=\overline{p\cdot x}$, including when $p$ is only
defined over $\bar k$.

In `basePoint_frobenius`, equality $\Phi(\bar y)=\bar x$ can be checked
after projection to $X$. By `isFrobenius_frobeniusIterate_overFrobenius_left`
the projected left side is $y$ precomposed with the spectrum map of
$u\mapsto u^q$. This is precomposition by the inverse of the automorphism
inducing $\sigma$, by `geometricFrobeniusField_pow_inv` in degree one.
Thus $\Phi(\bar y)=\bar x$ if and only if $y=\sigma x$. Taking
$y=p^{-1}\cdot x$ and using the group action law gives the equivalence
of the two predicates, so `Equiv.subtypeEquiv` restricts the original
bijection to their solution sets.
