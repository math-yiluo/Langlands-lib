# Telescoping the two outer Jacquet intervals

`jacquetZeta` proves `JacquetZetaStatement`. It identifies the Jacquet product
on a punctured neighborhood of zero, then uses the block evaluation in
`InitialZetaStatement` to extend the quotient holomorphically to zero.
The calculation begins with the Euler products, after the expansion of the
gamma factors.

## Cancellation at one weight

Fix a doubled GL weight $a$ and a spectral class $z$. Write $R=\sqrt q$,
$T=\exp(-s\log q)$ and $E(b)=1-zT R^{-b}/R^a$ for `jacquetEuler`.
Since $q>1$, the derivative of $T$ at zero is $-\log q\ne 0$. Thus as $s$
approaches zero off zero, $T$ approaches $1$ off $1$. In particular $T$
eventually avoids any prescribed single value, including the inverse of
$zR^{-b}/R^a$ when that coefficient is nonzero. This proves `jacquetEuler_ne`.

By induction on $k$, `jacquetInterval_eq` gives the identity of punctured germs

$$
\prod_{j=0}^{k-1}\frac{E(b+2j)}{E(b+2j+2)}=\frac{E(b)}{E(b+2k)}.
$$

The nonvanishing just proved permits cancellation of each interior factor
and makes $E(b)/E(b)=1$ in the empty case. The assumptions $2\le d\le t$
and $d\equiv t\pmod 2$ give $2k=t-d$ for $k=(t-d)/2$. Set
$M=-R^a/(RzT)$. By `rawZetaTerm_euler` the term of length $r>0$ before
reflection is $U_r=M^{r-1} E(1-r)/E(r-1)$. Since $|z|=1$, $M\ne 0$.
Subtracting the exponents of $M$ and using the two interval identities gives
`jacquetTerm_eq`, namely

$$
M^{t-d}\frac{E(1-t)}{E(1-d)}\frac{E(d-1)}{E(t-1)}=\frac{U_t}{U_d}.
$$

## Reflection and the sign

Induction over the spectral multiset preserves multiplicities. Intersecting
the resulting punctured neighborhoods for the finitely many weights gives
a common domain for multiplication. In the denominator of each block of
length $r\in\{d,t\}$, `jacquetProduct_eq` sends $i$ to $n-1-i$. This negates
$a=2i+1-n$, changing $1-zT/(R^a R^{r-1})$ into $1-zT R^a/R^{r-1}$.
The numerators stay fixed, giving the quotient of `zetaBlock` at $t$ and $d$.

For the inversion-invariant multiset $X$ and $n>0$, the second clause of
`InitialZetaStatement` provides analytic extensions with values
$\operatorname{blockSign}(n,r)^{X.\mathrm{count}(1)}$. The denominator value
is a sign, so the quotient of the extensions is analytic at zero. Distinct
Weil labels give exponent zero and equal labels give exponent one. For equal
labels the two signs agree if $n$ has parity opposite to $d$ and $t$. With
matching parity, a block contributes $-1$ for $r\le n$ in the even case
and for $n<r$ in the odd case. In both cases the signs differ exactly when
$d\le n<t$. The quotient thus has value `jacquetSign`, equal to $1$ when $d=t$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§7.4, pp. 130–131, with Lemma 7.3.1 on p. 127. The lengths here are
$n=2\alpha+1$, $d=2x+1$ and $t=2y+1$. The source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
