# Twisted slices in Cayley coordinates

`CayleySliceStatement` implements the moving and fixed coordinates for
`SliceDifferentialStatement` using the Cayley transform. The derivative
comparison comes from the proof of Proposition 4.8(a), §4.3, pp. 130–131 of
Varma, *On descent and the generic packet conjecture*. The first group
variable is inverted here. The Cayley calculation specializes this argument
to the case where the twist acts by inversion on the moving chart.

Use proper normed spaces $M,T$ with their Borel structures over a nontrivially
normed field $F$. Let $G,H$ be topological groups with injective homomorphisms
$H\xrightarrow{\iota} G\xrightarrow{\rho} A$ into a complete normed
$F$-algebra, and let $i:M\times T\to A$ be continuous linear. Assume
`ChartAddition` for open charts $e:M\times T\to G$ and $b:T\to H$.
Near zero require

$$
\rho(e(v))(1-i(v))=1+i(v),\qquad
\rho(\iota(b(y)))(1-i(0,y))=1+i(0,y).
$$

An additive map $\sigma$ on $A$ preserves the identity, reverses products,
sends $\rho(g)$ to $\rho(\theta(g)^{-1})$ for the given automorphism $\theta$,
and fixes $i(x,0)$. For $m\in H$, conjugation by $\rho(\iota(m)^{-1})$ sends
$i(x,0)$ to $i(Cx-x,0)$ and $i(0,z)$ to $i(0,Lz)$, with $C$ a continuous
linear equivalence on $M$ and $L$ continuous linear on $T$.

For $c(x,y)=(e(x,0),m b(y))$, the maps `sliceSource` and `sliceTarget` for
$c,b$ have invertible strict derivatives $P,Q$ in left translated coordinates
for $e\times b$, with additive Haar characters satisfying
$\Delta(Q)=\Delta(C)\Delta(P)$. The construction of the charts, the strict
linear term of their multiplication and the invertibility of $C$ are inputs.
