# Lifting tangent vectors through the section orbit

`Langlands.Ngo.sectionOrbit_tangent` proves tangent surjectivity at
extension-field points of $G\times\mathfrak c$ for the map
$(g,a)\mapsto \operatorname{Ad}(g)\epsilon(a)$. The hypotheses are
`PrincipalGradingStatement`, good characteristic, a scheme action
representing the adjoint action, and `IsKostantSection`.

## Dual numbers

For a field extension $K/k$, use `Lie.finiteCoordinates` and its
naturality under inclusion and reduction to write every Lie vector over
$D=K[\delta]/(\delta^2)$ as a jet $x+\delta v$. In these same coordinates
the adjoint representation of an infinitesimal group element with tangent
vector $y$ acts by

$$
x+\delta z\longmapsto x+\delta([y,x]+z).
$$

The first-order matrix multiplication is computed in the square-zero
extension. `adjointKernelDifferential_mulVec` identifies the matrix term
with the Lie bracket.

## The lift

At $(1,a)$ put $x=\epsilon(a)$. By `kostant_transverse`, write the target
displacement as $[y,x]+z$, with $z$ in the scalar-extended centralizer of
`principalPlus`. Extension of scalars on the defining span shows that
$x+\delta z$ is on the slice over $D$. The defining affine-test identity
for `IsKostantSection` therefore expresses this jet as the section at its
characteristic. This parameter reduces to $a$ by the section identity.
The infinitesimal group element for $y$ completes the lift by the jet
calculation above.

At $(g,a)$ first translate the given jet by the constant lift of $g^{-1}$.
The lift at the identity then gives a group element reducing to $1$.
Multiplying it on the left by the constant lift of $g$ yields the required
point over $(g,a)$ by the action law.
