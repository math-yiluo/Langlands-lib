# Proof of local density

`strictDensity` proves `StrictDensityStatement`. The underlying geometric
application is the change of variables in Varma, *On descent and the generic
packet conjecture*, proof of Proposition 4.8(a), §4.3, pp. 130–131.

Write $g=t^{-1}\circ f\circ e$. By the strict inverse function theorem, $g$
is a local homeomorphism at zero. Choose a small closed ball $B$ inside its
injectivity neighborhood for which `Analysis.exists_strictDerivative_ballChart`
gives $g(B)=A(B)$ and identifies the pushforward of $\mu|_B$ with the
restriction of $A_*\mu$ to $A(B)$. For compact $L\subseteq B$, evaluate the
identity on $g(L)$. The set is compact by continuity on $B$ and hence
measurable. Injectivity gives $B\cap g^{-1}(g(L))=L$, so
$(A_*\mu)(g(L))=\mu(L)$. The normalization
$\Delta(A)\,A_*\mu=\mu$ of the additive Haar character gives
$\mu(g(L))=\Delta(A)\mu(L)$.

Compose the inverse of $e$, the local homeomorphism for $g$, and $t$.
Continuity at the centers permits shrinking the source so that $f$ takes values
in the target of $t$, and both volume comparisons apply. Thus the restricted
map $d$ agrees with $f$ on its source. For a compact subset $K$ there,
$L=e^{-1}(K)$ is compact and contained in $B$. The two chart densities and
the ball identity give

$$\beta(d(K))=\mu(g(L))=\Delta(A)\mu(L)=\Delta(A)\alpha(K).$$

Taking real values yields the stated formula for images.
