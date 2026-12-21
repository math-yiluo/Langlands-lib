# Smoothness of the normalized spin trace

For a map $s$ from a real normed space into the compact spin group,
`SmoothRotationAt s x` requires each entry of the projected rotation to be
smooth at $x$. When $s$ is continuous at $x$, `SmoothRotationAt.trace`
shows that its normalized Clifford trace $\tau(s)$ is smooth there.

First, conjugating a Clifford word by the spin unit replaces its vector
factors by the corresponding rotated vectors. Induction on the length of the
word and expansion in the coordinate basis show that every fixed linear
functional of this conjugate is smooth. Applying `sum_realClifford_bimult_coord`
with the units of $a s$ and $s^{-1} b$ now expresses
$\tau(a s)\tau(s^{-1} b)$ as a finite sum of such functions divided by
$2^m$, for any fixed spin elements $a,b$. This argument for the product
only requires smooth rotation entries.

Take $b=s(x)$ and $a=b^{-1}$. Invariance of the trace under inversion
gives smoothness of $\tau(s^{-1} b)^2$. Since $\tau(s(x)^{-1} b)=1$,
continuity identifies $\tau(s^{-1} b)$ near $x$ with the positive square
root. Taking $a=1$ in the product and dividing by this nonvanishing factor
proves the result, including at zeros of $\tau(s)$.
