# The differential of the flag equations

`CartanFlagDifferentialStatement` is a linear algebra step for implicit coordinates on regular group elements. It gives uniqueness and formulas for variations satisfying the linearized flag equations.

Write $K=kN$ and $KT=aK$, with $K,N,T$ bracket-preserving units. In a Cartan root frame with real grading, $N$ is lower and $T$ upper. Let $P$ project onto the negative coordinates. Assume $1-T^{-1}P$ has nonzero determinant, equivalently the negative principal minor of $1-T^{-1}$ is nonzero.

Consider the variation $a\operatorname{ad}V$ of $a$. The variation $D$ of $N$ must satisfy the linearized bracket identity, vanish on the center and strictly decrease weights. The variation $U$ of $T$ must be upper. Impose also the linearization of $KT=aK$, keeping $k$ fixed. For the linear isomorphism $e=K(1-T^{-1}P)$ and $z=e^{-1}V$, the conclusion is
$$
D=-N\operatorname{ad}(Pz),\qquad U=T\operatorname{ad}(z-Pz).
$$
The assertion is conditional on the linearized equations and does not require the variations to arise from curves.
