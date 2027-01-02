# Recognizing a lift on induced objects

`Langlands.CategoryTheory.AdjunctionLift.inducedComparison_criterion` proves
[`InducedComparisonStatement`](InducedComparison.md). For the two adjunctions
$i\dashv r$ and $i'\dashv r'$, fix the comparisons $\phi_H:iH_b\simeq Hi'$
and $\psi_H:rH\simeq H_b r'$ for $H=F,E$, each pair satisfying `CounitCompat`.
We compose from right to left. The base isomorphism $\alpha:F_b\simeq E_b$
prescribes $\gamma:Fi'\simeq Ei'$ by
$$
 \gamma_Y\circ\phi_{F,Y}=\phi_{E,Y}\circ i(\alpha_Y).
$$

## Transposing the square

For any $f:FX\to EX$, put $Y=r'X$. The right comparison equation
$\psi_{E,X}\circ r(f)=\alpha_Y\circ\psi_{F,X}$ is equivalent to
$$
 r(f)\circ\psi_{F,X}^{-1}=\psi_{E,X}^{-1}\circ\alpha_Y.
$$
Transpose this square across $i\dashv r$. By
[`mate_iff_counit`](AdjunctionLiftProof.md) and `mateEquiv_counit`, the
transpose of $\psi_{H,X}^{-1}$ is $H(\varepsilon'_X)\circ\phi_{H,Y}$.
Thus the square becomes
$$
 f\circ F(\varepsilon'_X)\circ\phi_{F,Y}
 =E(\varepsilon'_X)\circ\phi_{E,Y}\circ i(\alpha_Y).
$$
Substituting the defining equation for $\gamma$ and cancelling $\phi_{F,Y}$
gives $f\circ F(\varepsilon'_X)=E(\varepsilon'_X)\circ\gamma_Y$. All steps
are reversible, proving `counit_square_iff`.

## Two tests and the unique extension

Take $X=i'Z$ and $f=\gamma_Z$. Precomposing the right comparison equation
with the isomorphism $r(\phi_{F,Z})$ and using the defining equation for
$\gamma_Z$ gives precisely `Intertwines` at $Z$. Hence the action condition
is equivalent to naturality at every $\varepsilon'_{i'Z}$.
By [`naturalOnImage_iff_counit`](CounitDescentProof.md) this tests **all**
maps $u:i'Y\to i'Z$. Indeed $u=\varepsilon'_{i'Z}\circ i'(u^\sharp)$ for
its adjunct $u^\sharp$, and $\gamma$ is already natural at $i'(u^\sharp)$.

For $\beta:F\simeq E$, its left comparison equation is equivalent to
$\beta i'=\gamma$ by cancellation of $\phi_F$. With this restriction,
naturality of $\beta$ at each $\varepsilon'_X$ gives its right comparison
equation by `counit_square_iff`. Thus extensions are exactly lifts.

Finally suppose all epimorphisms in $A$ are regular and $r$ is faithful.
Then `presentation` makes the target counits regular epimorphisms. Under
the action condition, `existsUnique_iso_of_regular` gives a unique lift,
hence a unique extension. Conversely, any extension gives the action
condition by `necessity`. Uniqueness fixes $\alpha$ and the comparison
maps. The argument requires neither faithfulness of $r'$ nor preservation
of coequalizers by $F$ and $E$.

## Scope

Cheng and Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`, `2607.10660.tex` (SHA-256
`fc746ea76fb5e30e7379ddaf477663d87598b16d8b6e2e133bb7a05296175f22`),
§2.6, lines 409–448, describe compatibility with adjunction maps. The proof
of Proposition 3.8.3, lines 1342–1373, specifies the four comparisons and
a base isomorphism to lift. The tests here are categorical deductions.
Applying them to those functors still requires verifying the action condition.
