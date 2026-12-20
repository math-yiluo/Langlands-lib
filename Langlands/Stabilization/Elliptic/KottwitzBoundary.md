# The connecting map and the regular elliptic coefficient

`KottwitzBoundaryStatement` gives the remainder of the exact sequence and the quotient of orders in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), printed p. 395, after (9.6.4), for a maximal torus $T$ satisfying `IsEllipticTorus`. The dual preimage torus $\widehat T_1$ and $\mathfrak K(T/F)$ use §§4.6 and 6.5. Write $Z=Z(\widehat G)$.

## Maps

`CentreSha` and `TorusSha` are the localization kernels $\ker^1(F,Z)$ and $\ker^1(F,\widehat T)$ in the notation of `Langlands.Stabilization.Coefficient.Centre`. The representations of the absolute Galois group on the character modules have open kernel. Indeed, over a finite extension the cocharacters are fixed and so is their quotient. `centreToTorusRep` precomposes a dual character with the projection from cocharacters onto the algebraic fundamental group. `centreToTorusSha` applies continuous cohomology in degree one and restricts to the kernels. Naturality of restriction proves that the image is locally trivial. This uses the same coefficient and restriction construction as `Langlands.Stabilization.Singular.DualCentre`, in the coordinates of the given torus.

For $\kappa\in\mathfrak K(T/F)$, `HasKottwitzBoundary` relates it to a class $c\in\ker^1(F,Z)$ when it has a lift $t\in\widehat T$ and $c$ has a locally constant cocycle representative $z$ satisfying

$$z(\sigma)(\bar x)=t(\sigma^{-1}x)/t(x)$$

for every cocharacter $x$, with $\bar x$ its image in the fundamental group. This is the connecting cocycle $t^{-1}\sigma(t)$, in the convention for a left action. The proposition asserts that the relation is the graph of a homomorphism $\delta$, with

$$\ker\delta=\operatorname{im}(\widehat T^\Gamma\to\mathfrak K(T/F)),\qquad
\operatorname{im}\delta=\ker(\ker^1(F,Z)\to\ker^1(F,\widehat T)).$$

The first image is also the image on components by the factorization in `KottwitzGroupStatement` and surjectivity of the component projection.

## Count

The proposition includes finiteness of both localization kernels and, writing $C$ for the cokernel of `centreToTorusSha`, the rational identity

$$\frac{|C|}{|\mathfrak K(T/F)|}=\frac{\tau_1(G)}{\tau_1(T)}.$$

Both factors are `Coefficient.tauOne`, computed from component groups and degree-one localization kernels. Identifying $|C|$ with the number of rational conjugacy classes in an adelic class requires the separate comparison (9.6.3).
