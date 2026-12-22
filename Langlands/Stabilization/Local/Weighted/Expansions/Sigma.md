# The recursive term of a stable expansion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.5(1), pp. 285–286, defines $\sigma_J$ for a quasi-split inner triplet,
a Levi space and a stable semisimple class. Fix compatible measures and a
system of functions as in II.1.9. Use the numerator coordinates of
`RationalSpace` with one positive denominator $N$ and the normalized
absolute value. The filter $p$ on regular classes specifies the semisimple
fibre and the rows $s$ are the sums for stable orbital integrals of the
Levi space, as in `StableGerm`.

## The two quotients

Write $D$ for `geometricAt A p`. Its intersection with `stableDual A s`
is `stableFibre p s`, written $D^{\rm st}$. The map `forgetStable` includes
this subspace into $D$. If $r$ is test restriction and $K$ its induction
kernel `orbitalAnn p r`, `stableAnn` is $K\cap D^{\rm st}$ in the stable
space. `stableInclusion` is the induced map
$$D^{\rm st}/(K\cap D^{\rm st})\longrightarrow D/K.$$
`stableCoefficient` tensors this map on the left with the identity of the
coefficient space, in particular $U_J$.

## One step of the recursion

Use `WeightedTransfer` indexed by the effective nonidentity parameters in
$Z(\widehat M)^{\Gamma_F}/Z(\widehat G)^{\Gamma_F}$, with their
multiplicities. Each entry has an ambient endoscopic datum. `contributes`
requires ellipticity and membership of $J$ among the lattices for the
corresponding numerator set $S'_i$ at the prescribed rank $n$. For each
contributing index the inputs are the smaller coefficient, the inclusion
of germ spaces and the inclusion of induction kernels. The latter uses
ordinary test restriction $r'_i$ from invariant tests of the endoscopic
group. This is distinct from transfer to stable tests. The common Levi
space allows quotient projection directly, without test transfer in (1).

For the weights $b$ and orbital basis $D_j$ of `rationalRhoJ`, `sigmaJ` is
$$
\rho_J|_{D^{\rm st}}-
 \sum_{i\text{ contributing}} i_M(G,G'_i)
   (\iota_{U,i}\otimes\pi_i)\,\sigma^{G'_i}_J.
$$
Here $\iota_{U,i}$ is inclusion of the germ space and $\pi_i$ is induced by
the identity on $D$ modulo the larger kernel. `endoscopicFactor` uses Levi
index one and the ambient `matrixCenterIndex`, giving the reciprocal index
of II.1.10. The sign of each subtracted term is implemented in its scalar.
The ordinary coefficient uses the weights of II.3.4(1) as supplied. A
common rank sign in an inverse expansion must be used consistently for the
ordinary and smaller terms.

The construction takes the effective family and the smaller terms as
inputs to the dimension recursion. Its codomain is $U_J\otimes(D/K)$.
The stable image assertion on p. 286 is an additional theorem of III.7.6.
