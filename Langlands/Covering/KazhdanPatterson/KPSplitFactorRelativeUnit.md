# The unit comparison on a split torsion factor

`KPSplitFactorRelativeUnit` is a local step in the reduction of the unit orbital identity of Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §5. It applies to the split alternative of `KPIntegralFactorJordan` over the coefficient field of the factor.

Let $g=su$ be a topological Jordan decomposition in $\mathrm{GL}_r(F)$ for the residue characteristic $p$. Suppose $s$ belongs to the standard maximal compact subgroup $K$, its characteristic polynomial splits, and $s^n$ is scalar. Assume $n$ is prime to $p$, its normalized absolute value is one, and $g^n$ is regular semisimple. Write $\Delta$ for `kpWeylDiscriminantFactor`. Then `kpSplitFactorRelativeUnit` gives the relative comparison with trivial weight

$$
 \Delta(g^n)\int 1_K(y^{-1}uy)\,d\nu(y)
 = \Delta(g)\int 1_K(y^{-1}gy)\,d\nu(y)
$$

for each common centralizer and measure as in `RelativeUnitComparison`.

First, `kp_regular_of_power` diagonalizes a regular semisimple power over its splitting field. Since the original matrix commutes with the power, it too is diagonal in this basis. Distinct powers of the entries imply distinct entries, and separability descends to the original field.

Now $g^n=s^n u^n$. Scalar invariance gives regularity of $u^n$, so both $g$ and $u$ are regular semisimple. The powers $u^{p^j}$ tend to one. The coprime power comparison for Weyl factors therefore yields $\Delta(g^n)=\Delta(u^n)=\Delta(u)$.

In positive rank `kpSplitTorsionRelativeUnit` uses `kpSplitTorsionLevi` to put $s$ into block scalar form by an element of $K$, carrying $u$ into the corresponding Levi. Conjugation preserves $K$, regularity and both Weyl factors. `RelativeUnitComparison.of_equiv` thus transports `kpLeviScalarRelativeUnit` back to the original elements. In rank zero the group is trivial and the comparison follows from `RelativeUnitComparison.central`.
