# The ordinary integral test at one geometric branch

Let $P$ be an `OrdinaryPlace` over a nonarchimedean local field $F$. Write
$L$ for its completed maximal unramified extension, $M$ for the base change
of the ambient integral model to the integers of $L$, and $x$ for
`completedVector`, the extension of the chart's ambient base vector to $L$.
The `branchTest` on the quotient by the full integral subgroup is the
geometric test of `LocalLieFamily.OrdinaryChart.completedTest`.

`branchTest_mk` computes this test on the class of $g$ as
$\operatorname{Ad}(g^{-1})x\in\operatorname{Lie}(M)(\mathcal O_L)$, using
the lattice of `RationalLie`. Indeed the representative picked by the
quotient is $gk$ for an integral $k$. Inverting the product puts $k^{-1}$
on the left, where `RationalLie.smul_mem_lattice` removes it.

For a Springer datum over a power series disc over a field and a group
isomorphism $p$ from the ambient points over $L$ to its loops at the
coefficient field, `BranchComparison` specializes `SpringerLieComparison`
to $M,p,x$. This assumes compatible disc and puncture isomorphisms, maps
of the ambient group and field space to the model and its Lie scheme,
universal closedness of the latter map, equivariance, compatibility of the
group map with $p$ on the puncture, and agreement of the reference field
with $x$ there. Under these hypotheses `branchTest_iff` identifies the
ordinary test on the class of $g$ with `IntegralOrbit` at $p(g)$ by
`SpringerLieComparison.integral_iff`. Both tests use the inverse translate.
