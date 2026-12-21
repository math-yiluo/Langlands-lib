# The gamma factors in the last inductive case of (⋆): proof

The theorem `mixedGamma` proves `MixedGammaStatement` (module `Langlands.Endoscopy.CoTempered.MixedGamma`). It is the scalar comparison of case (c) of the induction for (⋆) in §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), pp. 136–137.

## Notation

Fix the data `X`, the string `C` in case (c) and the expansion `H : MixedGamma.Expansion X C D'`. Write $P(c,l)$ for `H.P c l`, $n$ for `X.D.b`, $d$ for `C.d`, $t$ for `C.t`, $m$ for `C.m`, $k=(t-d)/2$, $a=d-1$ and $c=a+k$. Near zero put

$$F=\mathrm{string}(0,d-2),\quad B=\mathrm{pair}(a,1),\quad G=\mathrm{string}(c,k+1),\quad G'=\mathrm{string}(-c,k+1),\quad M=\mathrm{segments}(0,d-1,2).$$

## Splitting the strings

The string of length $l+m$ centered at $c$ is the string of length $l$ centered at $c-m$ times the string of length $m$ centered at $c+l$ (`Finset.prod_range_add`). Applied twice with $t=(k+1)+(d-2)+(k+1)$, this gives

$$\mathrm{string}(0,t)=F\,G\,G'.$$

With $k=0$ it gives $\mathrm{string}(0,d)=F\,B$.

## The outer strings

`H.segment` gives $G/P(c,k+1)=\mathrm{raw}(c,k+1)$ and $G'/P(-c,k+1)=\mathrm{raw}(-c,k+1)$ near zero. After the reflection identity of `RawZetaStatement` (its third conjunct), the product $\mathrm{raw}(c,k+1)\,\mathrm{raw}(-c,k+1)$ is the quotient `zetaBlock q Z n t / zetaBlock q Z n d`, factor by factor over the GL weights and the spectral multiset. For one weight $a'$ and one $z\neq0$ (`H.unitary` excludes $z=0$), write each `rawZetaTerm` as a power times a quotient of two reciprocal Euler factors `jacquetEuler`. Shifting the weight by $\pm c$ moves the Euler endpoints of the two terms of length $k+1$ to $\pm(d-1)$ and $\pm(t-1)$. Their power prefactors multiply to the power $2k=(t-1)-(d-1)$, so the product equals $\mathrm{rawZetaTerm}(z,a',t)/\mathrm{rawZetaTerm}(z,a',d)$. The first conjunct of `JacquetZetaStatement` identifies `jacquetProduct` with that zeta quotient near zero. Hence

$$\mathrm{jacquetProduct}=\frac{G}{P(c,k+1)}\cdot\frac{G'}{P(-c,k+1)}.$$

## The bookkeeping

`H.original`, `H.smaller`, `H.ordinary` and `H.cross` rewrite, near zero, the ratio for `X`, the ratio for `D'` and the cross ratio:

$$\frac{U(FB)^{m-1}FGG'}{D\,B^{m-2}\,P(c,k+1)P(-c,k+1)}=\frac{G}{P(c,k+1)}\cdot\frac{G'}{P(-c,k+1)}\cdot\frac{UF^{m-2}M}{D}\cdot\frac{F\cdot FB}{M},$$

with $U$ the common factor and $D$ the denominator of `D'`. Case (c) gives $m\ge2$ (`C.CaseC`). The identity then reduces to $B^{m-2}/B^{m-2}=1$ and $M/M=1$. Both hold near zero: $B=P(a,1)P(-a,1)$, and $M$ is a finite product of factors $P(\cdot,2)$, all nonzero there by `H.regular` (`Filter.eventually_all_finset`). The remaining identity of rational expressions is checked by `ring`.

## Dependencies

The proof uses `InitialZetaStatement`, `RawZetaStatement` and `JacquetZetaStatement` only as the hypotheses of the statement. It imports only `Langlands.Endoscopy.CoTempered.MixedGamma`. The splitting and evaluation lemmas are private to this file. It uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
