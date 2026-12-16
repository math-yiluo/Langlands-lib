# Normalization of a finite generically étale cover of a trait

The paragraph preceding Proposition 3.8.2 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, printed p. 49, uses the finite flat normalization of
the cameral cover with its Weyl action. This module isolates the commutative
algebra used for a possibly disconnected cover.

## Construction

For a commutative ring $R$, an $R$-algebra $C$ and a field $F$ over $R$,
write $D=F\otimes_R C$. The algebra `algebra R F C` is the integral closure
$B$ of $R$ in $D$. The comparison `generic R F C` sends $s\otimes b$ to
$s b$ in $D$. If $C$ is module finite over $R$, integrality gives a map
`pullback R F C` from $C$ to $B$ sending $c$ to $1\otimes c$. The composite
of its scalar extension with `generic` is the identity, as checked on the
two tensor factors (`generic_pullback`).

An action $\rho$ of a group $W$ on $C$ by $R$-algebra maps induces
`genericAction F ρ` on $D$ by acting on the second tensor factor. Restriction
to the integral elements gives `action F ρ` on $B$. The action laws follow
from composition of tensor maps and injectivity of the inclusion $B\to D$.
The formula on pure tensors gives `action_pullback`, and checking the two
factors of $F\otimes_R B$ gives `generic_action`. Thus the two comparison
maps respect the actions.

## Normalization statement

`NormalizationStatement` assumes $R$ is a discrete valuation ring with
fraction field $F$, $C$ is finite free over $R$, and $D$ is étale over $F$.
It asserts that $D$ is the total ring of fractions of $C$ via $c\mapsto
1\otimes c$, and that $B$ is the integral closure of $C$ there. It also
asserts that `pullback` is injective, `generic` is bijective and $B$ is a
finite free $R$-module of the same rank as $C$.

This formulation uses that the generic fibre of a finite flat cover of a
trait is obtained by inverting the nonzero base elements. In the resulting
finite-dimensional algebra every non-zero-divisor is a unit. Integrality
over $C$ and over $R$ agree by transitivity. The finite separable field
factors of $D$ are the reason one expects a finite normalization even
without an assumption of completeness on $R$.
