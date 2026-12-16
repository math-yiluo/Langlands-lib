# Spherical orbital transfer at every regular power

`KPSphericalOrbitalTransferStatement` is a local form of the comparison
in Flicker and Kazhdan, *Metaplectic correspondence* (1986), §11,
pp. 65–66 and Theorem 19, pp. 83–85. This module states the comparison
and contains no proof of it.

## Setting

Let $F$ be a nonarchimedean local field of characteristic zero containing
a primitive $n$th root of unity, with $n>0$ and $|n|_F=1$. The rank $r$
is at least two. The cocycle is the Steinberg model with integral
determinant twist $c$. The pairing $H$ can be the Hilbert pairing or its
inverse, with the Steinberg kernel character taking the indicated defects
to $H^{-1}$. The kernel of the Steinberg projection is assumed central.
Use a normalized integral splitting $D$, with image $K^*$ over the
integral subgroup $K$. The character $\widetilde\chi$ of the full
covering centre restricts to the given faithful character on the kernel
of the cover and is trivial on the intersection with $K^*$. Its value on
`scalarPowerLift` of $z$ is the ordinary central character $\chi(z)$.

## Identity and transfer convention

For each linear map $T$ taking the ordinary normalized dominant Cartan
basis to its covering counterpart, every spherical test $\varphi$ for
$K,\chi$ and every $x$ such that $x^n$ is regular semisimple, the
statement asserts

$$
 \Delta(x^n)\,\Phi(x^*,T\varphi)=\Delta(x)\,\Phi(x,\varphi).
$$

Here $x^*$ is `kpTwistedStarMap`, with the determinant correction,
and $\Delta$ is `kpWeylDiscriminantFactor`. Both orbital integrals use
the same regular right invariant measure on the left quotient by the
centralizer of $x$, as in `KPHeckeIntegralIdentity`.

The formulation uses the Cartan description in Kazhdan and Patterson,
*Towards a generalized Shimura correspondence* (1986), §3, Theorem 3.4,
and the orbital identity of §5, p. 209. For a tuple $a$ with nondecreasing
absolute values, the ordinary coset function at $\operatorname{diag}(a)$
has value `kpDiagonalHalfModulus F a` there. The covering coset function
is based at the section of $\operatorname{diag}(a^n)$ with value
`kpDiagonalHalfModulus F (a ^ n)`. The inverse central characters prescribe
the values on central translates. Only the restriction of $T$ to the
spherical algebra occurs. `mem_span_kpDominantCosetFunctions` gives
the relevant spanning property. `kpSphericalHeckeTransfer` gives a
transfer with these basis values. `kpHeckeIntegral` gives the equality
on regular diagonal powers that underlies the Satake description in §11.
Theorem 19 concerns the extension of that equality to all regular powers.

The unrestricted tame formulation uses the removal of the restriction on
the composite integers up to $r$ discussed in Flicker, *On the symmetric
square, unit elements* (1996), Appendix, pp. 520–522. For the unit
functions the all-torus comparison is `kpUnitHeckeUnrestricted`.
