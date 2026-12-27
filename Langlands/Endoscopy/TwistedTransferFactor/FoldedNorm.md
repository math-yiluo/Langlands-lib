# Norms for a restricted root and its double

`FoldedNormStatement` asserts that doubling is injective on the full restricted root set of a splitting frame over a separable closure. If $x$ and $2x$ are both restricted roots, then $x$ has no half in the set, and the root sums and the coroot sums agree at $x$ and $2x$.

For a [splitting frame](RestrictedGauge.md) $X$ let $R=X.\mathrm{restrictedSet}$, using restriction to the fixed subgroup. `rootSum` is the sum of the transported absolute roots over the [fibre](CorootFibre.md) of a given restricted character. The two equalities in the statement are

$$
\sum_{\alpha_{\rm res}=2x}\alpha=\sum_{\alpha_{\rm res}=x}\alpha,
\qquad
\sum_{\alpha_{\rm res}=2x}\alpha^\vee=\sum_{\alpha_{\rm res}=x}\alpha^\vee.
$$

The sums are in the character and cocharacter groups of the base changed torus, respectively. By [RestrictionFibresStatement](RestrictionFibres.md), these are sums over twist orbits. The first equality is the norm identity in (1.3.7) of Kottwitz–Shelstad. The dual identity uses the same pairing of the two halves of the longer orbit on coroots, as in (1.3.8). In the terminology of §1.3, $x$ has type R2 and $2x$ has type R3. The injectivity claim is restricted to $R$. It makes no assertion about torsion in the full character group of the fixed subgroup.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16, especially (1.3.3), (1.3.6)–(1.3.8) on restricted roots, norms and duality.
