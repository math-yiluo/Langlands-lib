# Transport from the closure of dilated conjugates

`Langlands.Endoscopy.Tempered.incidentFrame` proves `IncidentFrameStatement`
for the regular orbital comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Injectivity is open in the continuous linear maps from $B$ because the
domain is finite dimensional and the base field complete. By continuity
at $x$ and the closure hypothesis, choose one $w=u_n(g^{-1}\cdot X)$ for
which $C_w$ is injective and spans the Lie centralizer of $w$. Transport
by $g$ gives $C_X\circ L_n$. Injectivity of $C_X$ follows since $L_n$ is
bijective and the action of $g$ is injective.

Conjugation by $\rho(g)$ preserves commutation, and multiplying one
argument by a nonzero scalar preserves and reflects commutation. Thus if
$z$ centralizes $X$, then $g^{-1}\cdot z=C_w(b)$ for some $b$, so
$z=C_X(L_n b)$. Conversely $C_X(L_n b)$ centralizes $X$ since $C_w(b)$
centralizes $w$. Surjectivity of $L_n$ gives this for the entire image.

The commutator formula and injectivity of $i$ identify $\ker d$ with
$C_X(B)$. The dimension of the quotient follows by rank-nullity. Finally
`stabilizerFrame` applied at $X$ gives the two mass assertions.
