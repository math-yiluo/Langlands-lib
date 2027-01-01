# Partial evaluation of a stable basis element on Levi products

In Arthur, *A stable trace formula III*, §3, p. 40, (3.12) and (3.12′), the factors away from $v$ are held fixed in each summand. This module gives a local distribution for that evaluation starting from a prescribed global stable basis element $\delta$. It applies to the Levi classes and lift normalization in [StableBlockProducts](StableBlockProducts.md).

Fix once and for all the functional $\alpha$ supplied by `block_factor` for $\delta$. Its inputs are functions of tuples $j$ of local geometric distributions on the projected block. For a scalar function $t$ of such tuples and a local test class $a$ at $v$, `blockContract` gives the pairing

$$a\longmapsto \alpha\bigl(j\longmapsto t(j)j_v(a)\bigr).$$

It is linear in $t$ and is a local geometric distribution in the sense of `geometricAt`. Indeed, on a test vanishing as a germ every $j_v$ is zero, so the input to $\alpha$ is identically zero.

For a family $b$ of ordinary local classes, `blockSlice` takes $t(j)=\prod_{i\ne v}j_i(b_i)$. This local distribution depends only on the germs of the factors away from $v$. It vanishes as soon as one of those germs vanishes. At an exceptional place $v\in s$, with $a$ admitting projected support and all $b_i$ admitting compact lifts, `blockSlice_singleClass` identifies the pairing with the evaluation of $\delta$ on the restricted single-place class. The proof applies `distribution_singleClass` and the defining property of $\alpha$.

Thus a single choice of $\alpha$ works for all such tests and all exceptional places. The identity determines the pairing independently of the choice on the indicated products. It need not determine the extension to arbitrary multipliers or local classes.
