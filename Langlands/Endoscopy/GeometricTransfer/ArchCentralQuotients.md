# Central translation on archimedean orbital quotients

These results are consequences of the regular transfer identities of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–4, pp. 29–35. The normalization is that of `ArchMatching` and the central pair and multiplier are those of `ArchCentralMatching`.

## Descent

For aligned full stabilizer measures, `invariantMap` and `stableMap` descend the pullbacks $P_z f(x)=f(zx)$ and $P_w g(y)=g(wy)$ to the linear quotients $I$ and $SI$. On the stable side we also assume coherent measures. In each case evaluation at a regular point after pullback is evaluation at the translated point before pullback. This preserves the intersection of the orbital kernels. `stabilize_pull` shows that a linear map implementing the same pullback on the auxiliary invariant quotient commutes with passage to the stable quotient. The stable pullback is injective because one can evaluate at $w^{-1}\delta$ to recover any original evaluation. This uses only the forward measure alignment.

## Transfer and a fixed pair of tests

Let $L$ be a normalized transfer on the quotients. Assume `Compatible N b z w a`, the usual factor law, compatible measures, and alignment at both central points. `Compatible.transfer_eval` evaluates the transferred class at the translated strong row, uses the normalized row formula and then evaluates the transfer of the translated source test. If the strong rows determine the stable quotient, `Compatible.transfer` gives

$$
 P_w L(x)=a\,L(P_z x).
$$

Suppose $L([f])=[g]$. Under these same assumptions `Compatible.translate_iff` gives

$$
 L([P_z f])=[P_w g] \quad\Longleftrightarrow\quad a=1\ \text{or}\ [g]=0.
$$

Indeed a nonidentity scalar fixing $P_w[g]$ forces that class to vanish, hence $[g]=0$ by injectivity. Conversely the multiplier is invertible, so either condition suffices. This criterion concerns normalized local transfer for one pair of central points. It does not prove that the multiplier is trivial on a given subgroup.
