# The gamma factors in the last inductive case of (⋆)

`MixedGammaStatement` is the scalar comparison that finishes case (c) of the induction for (⋆) in §7.6. It is conditional on `InitialZetaStatement`, `RawZetaStatement` and `JacquetZetaStatement`. Write $X$ for the original data, $D'$ for the smaller mixed data and $C$ for the string from Lemma 7.2.3(1)–(3) with (4c) (`StarChain.CaseC`). Write $n$ for the fixed GL length `X.D.b`, $d=2x+1$, $t=2y+1$, $k=y-x=(t-d)/2$ and $m$ for the multiplicity at $d$. Case (c) has $m$ even and $m\ge 2$.

## The block change

Up to blocks common to both parameters, $\psi_0$ has $m-1$ blocks $\rho_1\boxtimes S_1\boxtimes S_d$ and one block $\rho_1\boxtimes S_1\boxtimes S_t$ where the smaller parameter $\psi_0'$ has $m-2$ blocks $\rho_1\boxtimes S_1\boxtimes S_{d-2}$ and one mixed block $\rho_1\boxtimes S_2\boxtimes S_{d-1}$. Passing from $\phi_{\pi_0}$ to $\phi_{\pi_0'}$ removes $m-2$ pairs $\rho_1|\cdot|_E^{\pm x}$ and the two twists $\rho_1|\cdot|_E^{\pm(x+y)/2}\boxtimes S_{y-x+1}$.

## Factor inputs

`MixedGamma.Expansion` collects separate factorizations of the modified gamma factors entering `StarFactors.ratio`, in the notation of `JacquetGamma.Expansion`. Write $P(c,l)$ for the factor of the GL parameter tensored with one Deligne segment of length $l$ and center $c/2$. Let

$$A(c,l)=\prod_{i=0}^{l-1}P(c+2i+1-l,1),\qquad B(c,l)=P(c,l)P(-c,l),\qquad M(c,k,l)=\prod_{i=0}^{k-1}P(c+2i+1-k,l).$$

So $A$ is `string`, $B$ is `pair` and $M$ is `MixedGamma.segments`; $M(c,k,1)=A(c,k)$, and $M(0,d-1,2)$ is the factor of the mixed block $\rho_1\boxtimes S_2\boxtimes S_{d-1}$. With a common factor $U$, the numerators $N$ and denominators $D$ have to satisfy

$$N_X=U\,A(0,d)^{m-1}A(0,t),\qquad N_{D'}=U\,A(0,d-2)^{m-2}M(0,d-1,2),$$
$$D_X=D_{D'}\,B(d-1,1)^{m-2}\,B(d-1+k,k+1).$$

The mixed block also enters through an A-parameter $A$ on the hatted side, of the Weil subgroup of `X.D.factors`. Its diagonal restriction is $\rho_1\boxtimes S_1\boxtimes(S_d\oplus S_{d-2})$ and its swap is $\rho_1\boxtimes S_2\boxtimes S_{d-1}$. Paired against the swap of the GL block, `MixedCross.ratio` must satisfy

$$\mathrm{ratio}=\frac{A(0,d-2)\,A(0,d)}{M(0,d-1,2)}.$$

This ratio is the inverse of the gamma quotient that Lemma 7.6.2 attaches to the component comparison.

All equalities of factors here are on a punctured neighborhood of zero. As in `JacquetGamma.Expansion`, each positive-length $P(c,l)$ must be nonzero there. Also $A(c,l)/P(c,l)$ must equal `raw`: the product of `rawZetaTerm` over the GL weights translated by $c$ and over a fixed unitary multiset closed under inversion. The multiplicity of $1$ in that multiset is $1$ exactly when the Weil labels `X.block` and $\rho_1$ agree, and $0$ otherwise.

## Conclusion

On a punctured neighborhood of zero,

$$\mathrm{ratio}_X=\mathrm{jacquetProduct}(q,Z,n,d,t)\cdot\mathrm{ratio}_{D'}\cdot\mathrm{ratio}_{\mathrm{cross}}.$$

Divide the original ratio by the smaller one and by the cross ratio. Since $A(0,d)=A(0,d-2)B(d-1,1)$, the residual product is

$$\frac{A(0,d)^{m-2}A(0,t)}{A(0,d-2)^{m-1}B(d-1,1)^{m-2}B(d-1+k,k+1)}=\frac{A(0,t)}{A(0,d-2)\,B(d-1+k,k+1)}.$$

This is the same residual product as in case (a), so its evaluation is `jacquetProduct` from §7.4. By `JacquetZetaStatement` its value at zero is `jacquetSign`. That is $-1$ exactly when $\rho_{\mathrm{GL}}\cong\rho_1$, $x\le\alpha<y$ and $\alpha\equiv x \bmod \mathbb Z$, where $n=2\alpha+1$. Otherwise it is $1$. The statement gives no value for the cross ratio. The component comparison of Lemma 7.6.2 accounts for that ratio.

The statement covers only the gamma factors. It does not construct the auxiliary parameter, the member $\pi'$ or the expansions, and it does not compare characters.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.2.3 p. 125, §7.4 pp. 129–131, Lemma 7.6.2 p. 135 and the computation completing case (c) on pp. 136–137. The paper multiplies the two gamma quotients and then removes the Lemma 7.6.2 factor. Here the cross ratio is a separate factor of the identity.
