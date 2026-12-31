# The prime factor with both variables covered

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§4.4, equation (4.4.1) and Lemmas 4.4.1–4.4.2, pp. 64–65, uses a third
lift to the root double cover. `PairedPrimeStatement` gives the common-torus
construction, the independence of that lift and the central transformations
in the two variables. It also compares two pinning functions at one lift.
The stable conjugacy calculation requires a separate identification of the
pinning ratio with a pairing.

All extensions here lie over the same group $S$. The variables in `pairedPrime`
are a pair $p=(y_H,y_G)$ with equal projection to $S$. Write $X$ for the Baer
difference of the two degree $n$ extensions $H,G$, with quotient map $\pi$.
The root double cover $R$ maps over $S$ to the common-degree root cover $T$
by $i$, acting on kernels by inclusion of complex roots of unity. A second
Baer difference $Z=T-X$ has quotient map $\sigma$. For a genuine character
$\eta$ of $Z$, `rootRestriction` gives $I(r,x)=\eta(\sigma(i(r),x))$.
The inputs are the two Baer difference maps, $i$, $\eta$, and a function
$P$ genuine on $R$. In the application $P$ is the pinning pairing.

`IsPairedPrime` asserts the restrictions of $I$ on both kernels and the
`IsPrimeOnTorus` laws for every scalar $\varepsilon$. For every lift $r$ of
the common point, the value is

$$\Delta_\varepsilon(p)=\varepsilon P(r)^{-1}I(r,\pi(p)).$$

Use $1$ for pinning normalization or the Whittaker scalar for Whittaker
normalization. Inversion in $\mathbb C$ takes zero to zero. The factor vanishes
exactly when $\varepsilon=0$ or $P(r)=0$. If $P(r)\ne0$, replacing $P$ by a
genuine $P'$ multiplies the value by $P(r)P'(r)^{-1}$. `shiftPair` translates
$y_H,y_G$ by kernel elements $a,b$. The value is multiplied by $ba^{-1}$,
so it is anti-genuine on the endoscopic side and genuine on the ambient side.
