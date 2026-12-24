# Stable global weighted characters

`GlobalStableStatement` treats Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.4.9 (2), p. 1201. In the quasi-split inner case
with trivial twisting character and for the stable terms on endoscopic groups,
use the stable orbital family in `Tests`. The formula on such a group is
$$
 (SI)^{\tilde G}_{\tilde M}(\pi_V\otimes c^V,f_V)
 = \sum_{\tilde L\supseteq\tilde M}
   \int_{i\mathcal A^*_{\tilde M}/i\mathcal A^*_{\tilde L}}
    s^{\tilde L}_{\tilde M}(c^V_z)\,
    (SI)^{\tilde G}_{\tilde L}
    (\operatorname{ind}^{\tilde L}_{\tilde M}(\pi_V\otimes z),0,0,f_V)\,dz.
$$
`StableLevis` indexes these Levis by their ambient dual Levi $l$ and a lift
in `lifts l` among its elliptic translates, as needed for (3)–(4) on p. 1202.
The measure on `GlobalWeights.Relative S l` uses the same coordinates on the
imaginary quotient for each lift.

## The factors

`StableWeights` gives the X.4.1 elementary blocks for the quasi-automorphic
parameter on the stable side. Each weight uses the indicated adjoint Euler
polynomials. For the centre $B$ of the lift inside the connected fixed centre
and weight kernel $K$, `leaf` multiplies the block by $[K:B]^{-1}$, the
normalization of the stable maximal weight on pp. 1179–1180. Use one base
block with $K=B$ for the normalized value one, and no blocks for an absent
weight. A rank-one block combines opposite weights with the same kernel.
The kernel, the weight spaces and their association are inputs. The binary
recursion `UnramifiedSystem.stable` uses the stable descent factors of
X.4.1 (2), p. 1181.

`StableInduction.eval` expands the second factor by X.4.7 (1), pp. 1198–1199.
In each `StableIntegral` the single-group non-invariant rows `J` of the
local twisted trace formula are given at the heights on the fibre above
zero. The restriction of the stable class is its constant term for the
local tuple. Apply the stable rows obtained by invariantization and
endoscopic subtraction to this tensor using `SemiGlobal.evaluate`, then
integrate over the fibre with measure `ν`. The scalar is the product of the
coefficient of the tensor constituent and `StableSplitting.factor`, with
Euclidean relative measures and the central index of VI.4.5. Use the
induced representation with relative twist $z$ and residual parameter zero.

## Stability

`StableLevis.stable` integrates these two factors and sums over the lifts.
`Converges` assumes the height integrability on each stable class for almost
every relative parameter and the integrability of each resulting weighted
term. These single-group analytic estimates are inputs. The conclusion is
linearity on the quotient and equality on any two tests with the same stable
orbital integrals. This is the stability argument on p. 1201, applicable to
any system with the stated expansion on stable classes.
