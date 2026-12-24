# From geometric root data to an integral root homomorphism

Fix a local Levi, two parabolic charts $a,b$, a root index $i$, and a rational Lie vector $z$. Write $K$ for the separable closure of the local field $F$ and $\nu$ for the extension of the additive valuation. The goal of `GeometricRoot.exists_rootHom` is the rational root homomorphism and displacement formula used in `RootShell`.

## The two integrality tests

`GeometricLie.IntegralDirection` requires the action of $f(t)$ to preserve membership in the geometric Lie lattice in both directions whenever $\nu(t)\ge 0$. Suppose a rational radical element $g$ extends to $f(st)$ for $s\in K$ of valuation zero and $t\in\mathcal O_F$. The parameter has nonnegative valuation by `ToralIntegral.value_nonneg_of_integer`. Equivariance of scalar extension for the adjoint action and `LocalModel.extend_mem_geometricLattice_iff` give preservation of the rational Lie lattice. Also, every rational character takes value one on the radical, so the valuation height vanishes. `RationalLie.mem_integralPoints_iff` then gives integrality of $g$ for a smooth model with connected reductive generic and special fibres.

`LocalLevi.CorootDiagonal` prescribes a lift of the image of each diagonal matrix with rational unit-group parameter $t\in F^\times$ to a geometric Levi point $n$. Each rational character $\chi$ of the Levi, evaluated at $n$, must give the extension of the multiplicative group point
$$
  t^{\langle\operatorname{res}(\chi),\alpha_i^\vee\rangle}.
$$
The change of coordinates `scaleSL2` preserves the diagonal under scalar extension. Thus the image of the corresponding rational matrix in the descended homomorphism factors geometrically through the Levi. The Levi inclusion is a monomorphism by the centralizer description of a chart. `GeometricLie.mem_range_of_extend_eq` gives a rational Levi lift. By cancellation its extension equals $n$. Naturality of extension (`sectionMap_map`) and its injectivity for the multiplicative group now prove the required rational character formula.

## Assembly

`GeometricRoot` bundles one geometric homomorphism with linked lines, radical displacements of slopes $d,-d$ for $d\in F$ of extended valuation at least one, the two integral directions and the diagonal condition. Assume $2\ne 0$ in $K$ and that the stabilizer of $z$ lies in the Levis of both charts. `LinkedLines.descend` supplies a rational homomorphism whose upper and lower coordinates are rescaled by $s,s^{-1}$, both of valuation zero. The preceding arguments verify the fields of `LocalLevi.RootHom`. The upper displacement has new slope $sd$ of valuation at least one along the same primitive line. `RootHom.transverse_of_geometric` then supplies the rational lattice vector for `TransverseAction`. This argument takes the geometric homomorphism and its properties as hypotheses.
