# The type 3 correction on the unramified reference diagram

`TypeThreeStatement` ranges over geometric data with the [torus correspondence](../../TransferFactor/ToralRelativeStatements.md). Its reference hypothesis uses the terms for that same datum, while the correction itself is defined on root products.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.2.2, p. 33, case (c), includes $\chi(z+1)$ in the product over orbits of
indivisible restricted roots. Here $z$ denotes the root norm and this case
occurs for a multipliable root with dual norm $-1$. Compare Waldspurger,
*Errata*, 3 November 2009, §2, on the type 3 factor in the twisted
endoscopy memoir. With division by two the argument is $(z+1)/2$.
At $z=1$ this contributes $1$ in place of $\chi(2)$.

`typeThreeChange` packages the product $C$ of these $\chi(2)$ as a complex
unit. `TypeThreeStatement` expresses three comparisons.

* For any `RootProduct` over a field of characteristic zero the corrected
  product in `Weighted` is the image in $\mathbb C$ of $\Delta_{II}/C$.
* For `RestrictedRoots` with χ-data, $C^2=1$. The opposite orbit has the
  inverse contribution. This includes symmetric orbits, which can have sign
  $-1$ individually.
* For geometric terms $P$ and a `Reference` match $o$ in residue
  characteristic greater than two, $C(o)=1$, by the condition on χ-data
  since two is a unit. Write $s$ for the splitting value in $P$. If $b$ is
  absolute for the prime convention, replacing $\Delta_{II}$ by
  $\Delta_{II}/C$ and $s$ by $i$ while keeping $\Delta_{III}$ fixed gives
  the same ratio $b(x)/b(o)$ exactly when
  $$\frac{i(x)}{i(o)}=\frac{s(x)}{s(o)}\frac{1}{C(x)}.$$

The equivalence is a comparison of numerical terms. It does not construct
cochains realizing the new splitting value or assert triviality of the
correction at an arbitrary match.
