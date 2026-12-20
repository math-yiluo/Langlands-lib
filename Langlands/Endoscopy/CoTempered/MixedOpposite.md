# The opposite-type branch of Lemma 7.6.2

`MixedOppositeStatement` is the last sentence of Lemma 7.6.2, $\langle s_u,\pi\rangle_\psi=\langle s_u,\pi'\rangle_{\psi'}=1$ when $\psi_{\mathrm{GL}}$ is not of the same type as $\psi_0$. It adds the comparison of local factors in that case and the final inductive step of case (c) of (⋆) in §7.6. It is conditional on `MixedGammaStatement`, `InitialZetaStatement`, `RawZetaStatement` and `JacquetZetaStatement`.

Write $X$ for the original data with member $\pi$, $D'$ for the smaller mixed data with member $\pi'$, and $C$ for the string of Lemma 7.2.3(1)–(3) in case (4c) (`StarChain.CaseC`). Write $\rho_{\mathrm{GL}}$ for the class `X.block`, $n=2\alpha+1$ for the GL length `X.D.b`, $\rho_1$ for `C.ρ`, $d=2x+1$ for `C.d` and $t=2y+1$ for `C.t`. The expansion `H : MixedGamma.Expansion X C D'` gives the gamma factors of both sides through one family `H.P` of Deligne segments tensored with the GL parameter. Its spectral multiset `H.Z` contains $1$ exactly when $\rho_{\mathrm{GL}}=\rho_1$. Write $R$ for `MixedCross.ratio` of the mixed block `H.A` against the swap of the GL block. By `H.cross` it is the inverse of the gamma quotient in Lemma 7.6.2,
$$\frac{\gamma_A(s,{}^c\psi_{\mathrm{GL}}\otimes(\rho_1\boxtimes S_1\boxtimes(S_{2x-1}\oplus S_{2x+1})),\psi_E)}{\gamma_A(s,{}^c\psi_{\mathrm{GL}}\otimes(\rho_1\boxtimes S_2\boxtimes S_{2x}),\psi_E)}.$$

## Hypotheses

* `X.D.su = none` and `D'.su = none`: the reflection $s_u$ has no component in the full component quotient on either side (`StarMember.value` at `none`). This is how `StarData` records that $\psi_{\mathrm{GL}}\oplus{}^c\psi_{\mathrm{GL}}^\vee$ is of the other type. The same convention is used for case (a) in `JacquetDataA.marks`.
* `X.block = C.ρ → X.D.b % 2 ≠ C.d % 2`. The blocks $\rho_1\boxtimes S_d$ of $\phi_0$ are of the type of $\psi_0$ (`StarChain.mem`). So if $\rho_{\mathrm{GL}}\cong\rho_1$ and $\psi_{\mathrm{GL}}$ is of the other type, then $n\not\equiv d\bmod 2$, that is, $\alpha\not\equiv x\bmod\mathbb Z$.
* `D'.b = X.D.b` and `D'.residualValue = X.D.residualValue`: the smaller data have the same GL block and the same residual member.

## Conclusions

1. `X.D.ambientValue = 1` and `D'.ambientValue = 1`, that is, $\langle s_u,\pi\rangle_\psi=\langle s_u,\pi'\rangle_{\psi'}=1$.
2. $R$ extends to zero with value $1$.
3. (⋆) for $D'$ (`StarData.Equation`) implies (⋆) for $X$.

## Mathematical route

The character values are values of characters at the identity of the component group (`AddChar.map_zero_eq_one`).

For the factor comparison, write $P(c,l)$ for `H.P c l`, a Deligne segment of doubled center $c$ and length $l$. The mixed block $\rho_1\boxtimes S_2\boxtimes S_{d-1}$ gives the $d-1$ segments $P(c_j,2)$ of length two with $c_j=2j+2-d$, $j<d-1$ (`MixedGamma.segments`). Their singles $P(c_j\mp1,1)$ are the strings centered at $\mp1$ of length $d-1$, and these have the same factors as the two strings in the numerator of `H.cross`:
$$\prod_{j<d-1}\mathrm{string}(c_j,2)=\mathrm{string}(-1,d-1)\,\mathrm{string}(1,d-1)=\mathrm{string}(0,d-2)\,\mathrm{string}(0,d).$$
Near zero, `H.segment` and `H.regular` therefore give
$$R=\prod_{j<d-1}\mathrm{raw}(c_j,2),\qquad \mathrm{raw}(c,2)=\prod_{i<n}\prod_{z\in Z}\mathrm{rawZetaTerm}(z,\,a,\,2),\quad a=2i+1-n+c .$$
The involution $(i,j,z)\mapsto(n-1-i,\,d-2-j,\,z^{-1})$ of the index set maps $a$ to $-a$, using $Z^{-1}=Z$ (`H.inverse`). At $s=0$, with $r=q^{1/2}$ and $A=r^a$, the term is $A(zr-A)/(z(Ar-z))$, and the terms at $(z,a)$ and $(z^{-1},-a)$ multiply to $1$. At the fixed index ($a=0$) the product over $Z$ is $\prod_{z\in Z}(r-z^{-1})/(r-z)=1$, again because $Z^{-1}=Z$. Since $|z|=1$ and $r>1$, a term has a zero or a pole at $s=0$ only if $z=1$ and $a=\pm1$. Now $z=1$ requires $\rho_{\mathrm{GL}}=\rho_1$ (`H.trivial`). Then $n\not\equiv d$, so $a\equiv n+d+1$ is even. Hence $R$ is analytic at zero with value $1$.

For the last conclusion, `MixedGammaStatement` writes the ratio of (⋆) for $X$ as `jacquetProduct` times the ratio for $D'$ times $R$. `JacquetZetaStatement` evaluates `jacquetProduct` at zero as `jacquetSign`, which is $1$ here, because its sign requires $n\equiv d\bmod 2$ when $\rho_{\mathrm{GL}}=\rho_1$. With both ambient values $1$, the same length $n$ and the same residual value, the value of (⋆) for $D'$ is the value for $X$.

In the paper, the computation after Lemma 7.6.2 absorbs the gamma quotient of the lemma into the product $\prod f_{\mu,a,y}/f_{\mu,a,x}$ of case (a). In the other type the lemma gives no gamma quotient, so the quotient must itself be $1$ at $s=0$. Conclusion 2 supplies this.

## Scope

The statement does not construct $D'$, $\sigma_0'$ or the expansion `H`, and it does not derive `su = none` from the parameters; these enter as data or hypotheses. It covers only the case where $\psi_{\mathrm{GL}}$ is not of the same type as $\psi_0$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.6.2 (p. 135), the completion of case (c) on pp. 136–137, and the evaluation in case (a) (§7.4).
