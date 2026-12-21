# The volume on the norm-one rational quotient

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.2, pp. 391–392, uses the canonical measures on the ambient group and connected centralizer. For a strongly regular rational element the centralizer is a torus $T$. Its contribution is

$$\tau(T)\int_{T(\mathbb A)\backslash G(\mathbb A)}
f(g^{-1}\gamma g)\,\frac{dg}{dt}.$$

To allow arbitrary $dt$, replace $\tau(T)$ here by the mass for $dt$ specified below. Multiplication of $dt$ by $c>0$ scales this mass by $c$ and the quotient measure in the integral by $1/c$.

## Measure convention

`AdelicVolume` records $dg$ on $G(\mathbb A)$ and $dg^1$ on the kernel of $H_G(g)(\chi)=\log|\chi(g)|_{\mathbb A}$ for rational characters $\chi$. For a $\mathbb Z$-basis of $X^*_F(G)$ and a continuous section $s$ of $H_G$ in the resulting coordinates it requires

$$dg=((v,h)\mapsto s(v)h)_*(dv\,dg^1).$$

Here $dv$ is Lebesgue measure, so the lattice $\operatorname{Hom}(X^*_F(G),\mathbb Z)$ has covolume one, as in the untwisted convention described in [Global coefficients](../Coefficient/Global.md). `AdelicVolume.quotient` divides $dg^1$ by counting measure on the left rational subgroup. `AdelicVolume.covolume` is the resulting real mass of $G(F)\backslash G(\mathbb A)^1$.

`AdelicVolumeStatement` is an internal analytic statement for connected reductive groups over number fields. Every Haar measure admits such data. The quotient measure is finite with positive mass, and two full measures are related by a positive factor $c$ exactly when their masses have that ratio. Any positive mass can be prescribed.

## Arithmetic inputs

Write $\tau_1(J)=|\pi_0(Z(\widehat J)^\Gamma)|/|\ker^1(F,Z(\widehat J))|$ using `Coefficient.tauOne`, the invariant in the coefficient of §9.4, p. 393. The explicit hypotheses `OnoVolume a m` and `KottwitzVolume a m` are the respective equalities

$$\operatorname{vol}_m(T(F)\backslash T(\mathbb A)^1)=\tau_1(T),\qquad
\operatorname{vol}_m(G(F)\backslash G(\mathbb A)^1)=\tau_1(G).$$

The first uses the dual torus of the maximal torus in `a`, the second the dual centre computed at `a`. For Tamagawa measures these are the numerical inputs from Ono's theorem and Kottwitz's Tamagawa number theorem respectively. The predicates specify the equalities for the indicated measures. `AdelicVolumeStatement` neither constructs the canonical arithmetic measures nor assumes either equality.
