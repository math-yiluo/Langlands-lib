# The Cartier pairing on primitive Witt covectors

`Langlands.DieudonneCovectors.PrimitiveCartierPairingStatement` states the
pairing clause of `FiniteDieudonneRealization.CompatibleWithDual` for the
explicit primitive covector modules. It makes no assumption of a classification
or an equivalence of categories.

Let $p$ be prime and $k$ a perfect field of characteristic $p$. Write
$W=W(k)$, $L=\operatorname{Frac}(W)$, and $\sigma$ for the extension of
Witt Frobenius to $L$. For a finite locally free commutative group scheme
$T$ killed by some power of $p$, let $M(T)$ be `ofGroupScheme p k T.G`, the
primitive full Witt covectors of its coordinate Hopf algebra. The statement
asks for a family of $W$-linear equivalences
\[
 e_T:M(T^D)\simeq\operatorname{Hom}_W(M(T),L/W)
\]
with $T^D$ the scheme Cartier dual. Writing $[z]$ for `fractionClass z` in
`TorsionValues p k`, the two adjunctions are, for every $z\in L$,
\[
 e_T(y)(Vx)=[z]\implies e_T(Fy)(x)=[\sigma z],\qquad
 e_T(y)(Fx)=[z]\implies e_T(Vy)(x)=[\sigma^{-1} z].
\]
For every homomorphism $f:T\to U$, naturality means
$e_U(M(f^D)y)=e_T(y)\circ M(f)$. Both occurrences of $M$ on arrows are
`pullbackCovector`, with `schemeDualMap f` giving the dual arrow.

See J.-M. Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque
47–48 (1977), III §5.2, printed pp. 155–157 for the torsion dual with its
operators and §5.3, pp. 157–160, especially Corollary 2 on p. 160 for the
natural equivalence. Fontaine's $A,K$ correspond to $W,L$ here. The left
module convention exchanges $F$ and $V$ in passing from the right action.
The literature ID is `fontaine-1977-groupes-p-divisibles` and the PDF SHA-256
is `72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`.
