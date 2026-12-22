# The L-group for a character of the pseudo-fundamental group

`CoveredLGroupStatement` gives (2.6.1) and the central case of (2.6.3)
in T. Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, pp. 32–33 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
It treats characters factoring through $\tilde\pi_1(G)$. The limit in
(2.6.2) for general hypercocycles is outside this statement.

Let $G$ be quasi-split and let $\rho$ denote the Galois action on its
algebraic fundamental group. For $n>0$, the character
$x:\tilde\pi_1(G)\to\mu_n(\mathbb C)$ used for the finite pushout has a
unique representative $t$ in `TwoCocycle ρ` in the sense of `Represents`.
This means $x(\chi)=\chi(t)$ in $\mathbb C^\times$ for every $\chi$.
The representative satisfies $t^n=1$. The L-group construction takes $t$
as input and works for arbitrary central cocycles, independently of $n$.

## Ordinary dual data

Write $q:W\to\Gamma$ for a continuous homomorphism. Take the identity for
the Galois form or the Weil projection for the Weil form. `DualExtension`
records exactly the data used from the ordinary L-group. These consist of
a topological extension $D\to E\to W$ with continuous homomorphic splitting
$s$ and an identification of the analytic character group of the algebraic
fundamental group with the centre of $D$. Conjugation in $E$ acts on the
centre through $q$ and $\rho$. In the application $D=\widehat G$ and $s$
is the pinned splitting. The construction is general in these data. It
does not construct a pinning or characterize which groups $D$ realize the
dual root datum.

## Multiplication and change of cocycle

Write $p:E\to W$ for the projection and $\kappa$ for the composite of the
centre identification and the kernel inclusion. Put
$T(w,v)=t(q(w),q(v))$ with the analytic coefficient topology.
`CoveredLGroup A t` has underlying space $E$ and product
$$e*f=\kappa(T(p(e),p(f)))\, e f.$$
In pinned coordinates this gives
$(g,w)*(h,v)=(g\,{}^wh\,T(w,v),wv)$. The order of the factors in $D$
matters. Only the cocycle takes values in its centre. This realizes the
noncommutative version of the product in `TorusLGroup`.

`CoveredLGroup.Law` asserts a topological group and a topologically exact
sequence with the same kernel and projection. The original section is a
continuous section with factor set $T$. For another cocycle $u$ write $U$
for its pullback. Given a continuous central cochain $c$ satisfying
$$c(wv)T(w,v)=U(w,v)c(w)\,{}^wc(v),$$
there is a unique topological group isomorphism with formula
$e\mapsto\kappa(c(p(e)))e$ from the twist by $t$ to the twist by $u$.
It fixes the kernel and commutes with projection. This equation specifies
the direction of the comparison without any choice of sign for naming the
differential.
