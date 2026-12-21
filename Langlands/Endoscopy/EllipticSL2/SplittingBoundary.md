# The boundary class of the elliptic SL₂ splitting matrix

Let $d$ be a nonsquare over a characteristic-zero field $F$, put
$E=F[\omega]$ with $\omega^2=d$, and fix an embedding $\tau:E\to K$ into
a separable closure. Write $u=\tau(\omega)$ and $g=$ `eigenbasis` at $u$.
The upper root vector has scale $t\in F^\times$ and the positive root has
$a$-datum $2u$.

In these coordinates the matrix expression from Langlands–Shelstad,
*On the definition of transfer factors*, §2.3, is
$$
  g\,m(\sigma)\,\sigma(g)^{-1},\qquad
  m(\sigma)=\begin{cases}
    1 & \sigma(u)=u,\\
    \operatorname{diag}(2u,(2u)^{-1})
      \begin{pmatrix}0&t\\-t^{-1}&0\end{pmatrix} & \sigma(u)=-u.
  \end{cases}
$$
`splittingMatrix` is this expression. `splittingBoundaryCocycle_matrix`
identifies it for every $\sigma$ with the image under `schemeEmbed` of the
explicit locally constant norm-one cocycle `splittingBoundaryCocycle`.
Its class `splittingBoundaryClass` is the boundary of `splittingUnit`,
namely $4dt$.

## Derivation and scope

The embedding is determined by the image of $\omega$. Thus fixing $u$ is
equivalent to $\sigma^{-1}\tau=\tau$. In this case $\sigma(g)=g$.
Otherwise $\sigma(u)=-u$ since $u^2=d$. Conjugating the displayed matrix
by $g^{-1}$ reduces to `splittingTerm_standard` with first diagonal entry
$4u^2t$. The diagonal entries therefore agree in both cases with those
obtained by `eigenbasis_diagonalizes_geometric` and
`quadraticBoundaryCocycle_coordinate` for the parameter $4dt$.
`quadraticBoundaryClass_spec` gives the boundary identity.

For a character satisfying `IsNormCharacter` and under `LocalClasses d`,
`splittingBoundaryClass_character` evaluates this class as
$\kappa(-1)\kappa(t)$, using `normWeight_splitting` and the norm of
$2\omega$. This computes the explicit matrix expression. Identifying a
particular abstract split pinning and its Tits representatives with these
matrices, and identifying a pairing with the norm character, are separate
comparisons.
