# The principal cocharacter and the square action

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3 and the
argument preceding Lemma 2.2.5, pp. 31–32, uses a square root to lift the
Kostant section to a quotient with dilation. This module proves the split
equivariance underlying that construction.

`principalGm` is the homomorphism from the multiplicative group into the
pinned group obtained by composing the sum of the positive coroots with
the inclusion of the torus. It is the cocharacter denoted by $2\rho$ in
that argument. Its pairing with a root is twice the height of the root by
`pairing_principalCocharacter`. The weight space of weight $2j$ therefore
contains the full principal grade $j$, including the toral part for $j=0$.

On points over any algebra, `KostantSquare.grade` evaluates this weight
as $(t^2)^j$. Applying the adjoint action after homothety by $t^2$ thus
leaves the degree $-1$ vector $x_-$ unchanged. Each coefficient of the
centralizer part in degree $j$ is multiplied by $(t^2)^{j+1}$, which is
exactly `kostantScale` at $t^2$.

For a characteristic map and Kostant section in good characteristic, the
bijection in `kostantCoordinates` lets us apply this computation at every
point of the base of invariants on every affine test. The formula for
`kostantPoint_dilate` gives the corresponding action on the parameter.
By naturality and detection of equality on affine tests,
`IsKostantSection.square` proves on arbitrary test schemes that
$$
\epsilon(t^2\cdot a)=\operatorname{Ad}(2\rho(t))(t^2\epsilon(a)).
$$
