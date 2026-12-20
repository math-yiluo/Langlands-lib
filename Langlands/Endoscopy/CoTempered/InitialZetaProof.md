# The single-block special value

`initialZeta` proves `InitialZetaStatement`, the zeta calculation from Lemma 7.3.1 and the following product in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, pp. 126–128. `zetaBlock_value` gives the full product separately.

Write $R=\sqrt q$, $A=R^a$, $k=d-1$, $B=R^k$, $T=\exp(-s\log q)$. For $|z|=1$ a zero at the origin of the denominator $1-zTA/B$ forces $A=B$ by norms, hence $a=k$ by strict monotonicity and $z=1$. Off this exceptional case the entire quotient is analytic at zero. With $D(z)=1-zA/B$ and $v=R^{a(d-2)}=(A/R)^k B/A$, its value factors as

$$
 v\,(-1/z)^k(-z)\,D(z^{-1})/D(z).
$$

Multiplying two distinct mutually inverse classes cancels the last ratios and the phase factors, leaving $v^2$. For $-1$ the value is $v$, and for $1$ it is $(-1)^d v$ in the regular case. When $z=1$ and $a=k$, the numerator and denominator both contain $1-T$. The derivative of $T$ at zero is nonzero, so $T\ne 1$ on a punctured neighborhood. Cancelling there gives an analytic extension with value $(-1)^k v$.

Strong induction on the spectral multiset removes one inversion-fixed element or a pair of distinct inverses at a time. The product for one weight acquires one factor $v$ per element, with the sign at $1$ raised to its multiplicity. The empty multiset gives the constant $1$.

Finally the doubled weights $2i+1-n$ sum to zero by reflection $i\mapsto n-1-i$, so the powers of $R$ cancel. For each copy of $1$ the regular sign would contribute $(-1)^{dn}$. The exceptional weight reverses this precisely when $d$ and $n$ have equal parity and $d\le n$, at index $(n+d)/2-1$. Splitting on parity and this inequality gives `blockSign n d`, including the endpoint $d=n$.
