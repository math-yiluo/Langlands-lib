# Comparison of Weil cochains for inflated data

`ReductionParameterStatement` gives the cochain identity of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Proposition 5.4.6(2), pp. 1268–1273, with the dual
map of Construction 5.1.5 and Proposition 5.5.1 for (5.5.1), pp. 1259–1260
and 1274 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

For a reduction $π:R\to A$ over $f:S\to T$ write $p$ for a gauge on
$A$, $r$ for `WeilChoice.chiParameter` and $q$ for the Weil projection.
The claim is that there exists a single $z\in\widehat S$ such that

$$\widehat f(r_{p,χ}(w)) = z\,r_{p\circ π,\operatorname{inf}χ}(w)\,
{}^{q(w)}z^{-1}\qquad(w\in W).$$

Here $\widehat f$ is `analyticPull (torusLatticeHom F K f)`. Either choice
of coset representatives can be made independently. At $f=1_S$ this is
the comparison on a single torus. The formulation is algebraic and hence
also applies to continuous data. It uses the two Artin families and their
compatibility with stabilizer norms. Existence of χ-data on the source
is the local input for the quadratic comparison in `ReductionInflation`.

One way to see the comparison is to use the coordinates of
`ReductionFactors`. Repeat the target factors along $π$ and divide by
the source factors. The local Tits signs cancel because the gauges
correspond. The ratios $d_w(a)$ satisfy the ordinary cocycle law for the
permutation action on functions of $a$, with inversion at the opposite
index. The stabilizer norm identity gives $d_w(a)=1$ when $w$ fixes $a$.
Thus transport from one base point of each orbit gives
$d_w(a)=b(a)/b(w^{-1}a)$. To impose $b(-a)=b(a)^{-1}$, divide $b(a)$ by
a chosen square root of $b(a)b(-a)$, using the same root for equal values.
This leaves the ratios unchanged since the product is orbit invariant.
Evaluating these normalized scalars at the positive labels gives the
coboundary witness. Summing the labels over each fiber is exactly (5.5.1).

For ζ-data the ordinary cochain is `WeilChoice.product`, without the
gauge correction. The statement also compares these ordinary cochains
by a witness $t$ and compares the cochains for $χζ$ by $zt$. This is the
quotient argument for a change of data, using multiplicativity of the
orbit products and the cancellation of the gauge corrections.
