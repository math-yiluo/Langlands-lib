# Orbital measures in a strongly regular elliptic class

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.2, pp. 391–392, uses the quotient of the canonical measures for ordinary and stable orbital integrals. For the strongly regular terms the full centralizer is a torus, so both component factors are one. The local signs of the centralizers are also one.

## Transport

Fix an inner identification $\psi:J\to G$ and a strongly regular elliptic representative $\gamma_0\in J(F)$ with centralizer $T$. Let $x$ be an adelic element in the indicated geometric class, and write $B=\bar F\otimes_F\mathbb A_F$. `InnerIdentification.Carried` requires a continuous group isomorphism with continuous inverse

$$\phi:T(\mathbb A_F)\longrightarrow Z_{G(\mathbb A_F)}(x)$$

and a $g\in G(B)$ satisfying $gxg^{-1}=\psi(\gamma_0)$ and $g\phi(t)g^{-1}=\psi(t)$ over $B$. The centralizer measure must be $\phi_*dt$. `RegularOrbitalData` requires these measures to transform by conjugation and the corresponding quotient measures to satisfy the Weil integral formula, via `RegularOrbitalMeasures` for the identity twist. It also chooses representatives of rational and adelic conjugacy classes separately.

## Sums and normalizations

Write $v_T$ for the norm-one covolume of [AdelicVolume](AdelicVolume.md) with the given $dt$. For the rational representatives $c$ in the image of a reference stable class $z$, `rationalValue` is $v_T O_c(f)$ at the diagonal point. `regularTerm` sums first over these rational classes and then over the reference stable classes. The intended reference group for the regular term in §9.3 is the quasi-split inner form. `orbital` is $O_x(f)$ at the chosen representative of an adelic class. `normalized` and `stableOrbital` are respectively

$$O_x^1(f)=\frac{v_T}{\tau_1(T)}O_x(f),\qquad
SO_z^1(f)=\sum_x O_x^1(f).$$

These sums use `finsum`. Compactness and integrability are addressed by [RegularOrbitFiniteness](RegularOrbitFiniteness.md).

`RegularOrbitalDataStatement` asserts existence with any prescribed full group and torus volume data and existence with torus covolumes equal to $\tau_1(T)$. For any choice of coordinates at a maximal torus of $G$ one can also choose the ambient measure to satisfy `KottwitzVolume`, so its norm-one covolume is $\tau_1(G)$ at the same time as the reference tori satisfy `OnoVolume`. For fixed ambient Haar measure and a continuous compactly supported test it asserts independence of the products $v_T O_x(f)$, the normalized orbital integrals and the regular term from the torus measures and representatives. The value at a rational representative is identified with the product for its localization. The explicit hypothesis `RegularOrbitalData.Ono` is `OnoVolume` for every reference torus. Under it the normalized integrals agree with the ordinary ones, which gives the Tamagawa formula when using the canonical measures. The existence of measures with the specified masses is a scaling assertion, independent of the evaluation of canonical measures.
