# Relative splitting coordinates of the descent scalar

Fix a root chart, a pinned ambient torus $t$, a Lie splitting $p$, a map
$j$ of the stabilizer into the ambient torus and a Weil representative $Z$.
`DiagramTransferRoots.relativeConstant` is the product of the leading
root constant, the type 3 correction and the inverse pairing of the
[relative cycle](DiagramScalar.md) with $Z$. The relative cycle multiplies
$t$'s representative by the push of the **inverse** Lie splitting cocycle.
This sign uses a transporter acting on the left.

The calculation concerns Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, pp. 154–155. The group factor uses
Mœglin–Waldspurger I.6.3(13) without the discriminant. The correction
of §2 of Waldspurger's errata is retained when comparing the explicit
root products. `lieOrbit_scalar` applies the group regularity test to
get a nonzero linear product, identifies the [matched Lie base
value](DiagramLieFactor.md) and cancels its character in the absolute
scalar using the restriction of the dual pairing. The result equals
`relativeConstant` times the inverse first extension value and the
second extension value. On the normalizing cosets both values are one.
There is no Lie coordinate or refinement element in `relativeConstant`.
This is a calculation with the fixed chart and pinnings. It does not
compare different tori.

Write $i$ for the embedding on simply connected points, $R_t,R_p$ for
the two pinned products of the coroot and Springer terms, and suppose
$g_t=g_0 i(g_p)$. In ambient coordinates `LieSplitting.relative_coord`
gives the first component at $\sigma$ as

$$
R_t(\sigma) i(g_p)^{-1} (g_0^{-1}\sigma(g_0)) i(g_p) i(R_p(\sigma))^{-1}.
$$

Indeed $i(\sigma(g_p))$ cancels in the group product by equivariance.
On inertia this is one if $g_0$ is fixed there and the pinned products
agree there under $i$. For `relativeConstant_one` assume this inertia
condition and membership of the displayed expression in the embedded
integral subgroup for all $\sigma$. Injectivity of the ambient torus
coordinates transfers both assertions to the relative cycle. Under
the point reciprocity, Frobenius and Lang hypotheses, with trivial
inertia on the Weil cocycle and zero valuation of the second coordinate,
`PointReciprocity.integral` makes the pairing one. Unramified root
characters with unit parameters and the period and residue characteristic
bounds give both root constants equal to one by `DiagramTransferRoots.normalization`.
These hypotheses include the integral data needed for the calculation.
