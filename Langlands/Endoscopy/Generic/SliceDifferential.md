# Differentiating the two twisted slice maps

`SliceDifferentialStatement` gives both derivative inputs to
`TwistedSliceStatement` and the ratio of Haar characters. It implements a
slice version of the differential calculation in Varma, *On descent and the
generic packet conjecture*, proof of Proposition 4.8(a), §4.3, pp. 130–131.
Inverting the first group variable accounts for the signs. For an involution,
the moving directions have eigenvalue $-1$ and the fixed directions have
eigenvalue $1$.

Let $G,H$ be topological groups, $\theta$ an automorphism of $G$, $\iota$
a homomorphism from $H$ to $G$, and $m\in H$. Use open charts $e:M\times T\to G$
and $b:T\to H$ centered at the respective identities on proper normed spaces
over a nontrivially normed field, with their Borel structures. Require
`ChartAddition` for both charts, meaning multiplication in the chart minus
addition has zero strict derivative at the origin. Fix a continuous linear
equivalence $C$ on $M$ and a continuous linear map $L$ on $T$. Assume the
following identities near zero in the indicated variables.

$$
\begin{aligned}
  \iota(b(y)) &= e(0,y), &\theta(e(x,0))^{-1}&=e(x,0),\\
  \iota(m)^{-1} e(x,0)\iota(m)&=e(Cx-x,0), &m^{-1}b(z)^{-1}m&=b(-Lz).
\end{aligned}
$$

Take $c(x,y)=(e(x,0),m b(y))$. Then `sliceSource` and `sliceTarget` for
$c,b$ are continuous at zero and have invertible strict derivatives $A,B$ in
left translated coordinates for the chart $e\times b$. The additive Haar
characters satisfy $\Delta(C)\Delta(A)=\Delta(B)$. The hypotheses concern the
local chart identities. The existence of such charts and the invertibility
of the moving block $C$ are separate issues.
