# Selection by the character of a compact open subgroup

Let $G$ be a totally disconnected locally compact Hausdorff group with
Haar measure $\mu$. For an admissible finite-dimensional complex
representation $\tau$ and a compact open subgroup $K$, `compactSelector`
is the function
\[
  f(g)=1_K(g)\operatorname{tr}\tau(g^{-1}).
\]
Smoothness makes the representation locally constant, as can be checked
on a finite basis. Thus $f$ is a Schwartz–Bruhat function.

For any finite-dimensional admissible $\rho$,
`compactSelector_distribution_ne_zero_iff` identifies nonvanishing of
$\operatorname{tr}\rho(f)$ with existence of a nonzero $K$-intertwiner
from $\tau$ to $\rho$. In particular the trace on irreducible $\tau$ is
nonzero. Now suppose $K$ is normal with abelian quotient and $\mu$ is
also right invariant. If both representations are irreducible and
$\rho(f)\ne 0$, `exists_twist_of_compactSelector` shows that $\rho$ is
equivalent to a twist of $\tau$ by a character trivial on $K$.

## Origin and proof

Compute the distribution as an integral by taking the trace in a basis
and applying `Hecke.integratedAction_dual` to each diagonal entry.
Restriction of the integral to $K$ gives the character pairing for the
induced Haar measure, so `compactCharacterInnerProduct_ne_zero_iff` gives
the intertwining criterion. The identity witnesses the self-pairing.

For normal $K$ the test is conjugation invariant. By change of variables
in the integrated action and `admissibleSchur_scalarEndomorphism`, its
operator on an irreducible representation is scalar. A nonzero scalar
has nonzero trace here. Apply `Clifford.exists_twist_intertwining` to
the resulting subgroup intertwiner and use irreducibility to get an
equivalence. Moving the twist to the other side inverts the character.
