# Conjugacy classes above regular powers

Fix a field $F$ and $g\in\mathrm{GL}_r(F)$ regular semisimple. `regularRootClassEquiv` identifies the solutions of $y^n=g$ with `powerClassFiber n g`, the conjugacy classes whose $n$th powers are conjugate to $g$. Surjectivity follows by conjugating a representative. If two roots are conjugate, the conjugating element centralizes their common power and therefore either root, by `glCentralizer_pow_of_regular`.

Suppose $g=x^n$. The equivalence `regularPowerClassEquiv` indexes these classes by the $n$th roots of unity in the characteristic polynomial algebra of $g$. Indeed, the cyclic basis of $g$ identifies commuting invertible matrices with units of this algebra. Multiplying the preimage of $x$ by a root of unity gives another root. Conversely the quotient of two preimages of roots is an $n$th root of unity.

If $n>0$ and $F$ contains a primitive $n$th root of unity, then for any decomposition of this algebra as a product of $k$ fields over $F$ the number of classes is $n^k$. The proof transports the roots of unity under the decomposition and counts the choices separately in each field. This generalizes the elliptic count in `KPTraceEllipticPower`.

## Regrouping regular terms

`hasSum_of_powerClassFiber` applies the theorem on sums over fibres to the power map `kpClassPower` on conjugacy classes. For a KP cover over a number field of rank greater than one satisfying Mezo's first assumption, `KPTraceCoverData.hasSum_regular_of_power` uses this regrouping to transfer a convergent sum of linear class terms $f$ to covering terms $g$. It assumes that $f$ is supported on classes whose powers are regular semisimple, that $g$ is supported on regular semisimple classes with good lift and that

$$n^k f([x])=g([x^n])$$

for each regular power and each decomposition as above. By `KPRegularPowerDescent` the covering support consists only of power classes. Over such a class the displayed assumption makes the linear terms equal, so summing them gives the required value. Off the regular power locus every term vanishes. The argument proves the convergence and value of the covering sum from the hypotheses and leaves the per-root identity to be established for the intended distributions.
