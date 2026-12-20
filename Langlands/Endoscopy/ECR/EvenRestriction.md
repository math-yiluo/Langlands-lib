# Determining the tempered tail when the multiplicity is even

This calculation concerns Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
Theorems C.4.3 and C.4.4(2), pp. 174–176. It works in the positive cone
of irreducible classes. The parameters and characters are those of a
`DerivativeSystem`.

## Inductions without new generators

`SeparatesAt` means that the generator values distinguish the members at
one parameter. `PairRestriction.member` reads the parameter and the old
character of any constituent of a pair induction. If all added blocks
already occurred, these values determine the character at every generator.
`PairRestriction.irreducible` picks a constituent of a nonzero induction,
uses separation to force every other nonzero entry to have the same label,
and uses the bound one on each entry to conclude equality with one basis
vector. `PairRestriction.repeated` gives the repeated induction condition
in `UnitaryLine` when the inducing pair is already contained in the parameter.
`UnitaryLine.of_restriction` then constructs the line from the commutator,
reducedness, reciprocal occurrence and these packet assumptions.

## Even multiplicity

`EvenRestriction` uses the data of `PreviousDerivative`. In the intended
application $k$ counts the copies of $(b,d)$ in $\sigma$. One first induces
from $r$ by a single full segment and chooses a constituent $s$, then uses
$\ell$ more full segments to obtain $\sigma$. The hypotheses record this
occurrence, the packet restrictions on both inductions and on the induction
by $\ell$ shorter segments out of $r$, the multiplicity bound on this last
induction and separation in its target packet.

`original` proves $k=2+2\ell$ in the course of showing
$\phi_\sigma=\phi_r+k[(b,d)]$ and that the two characters agree on $\phi_r$.
`tail` uses vanishing of the full derivative and `Criterion` to deduce that
if $d>2$ then $(b,d-2)$ occurs in $\phi_\sigma$. It must already occur in
$\phi_r$ because the removed copies all have length $d$. If $d=2$, the
shorter induction contributes no blocks. Faithfulness of the shorter
induction gives nonvanishing at each iteration. Applying the preceding
irreducibility argument now yields a single $\tau$ with

$$B^\ell[r]=[\tau],\qquad
\phi_\tau=\phi_\sigma-k[(b,d)]+(k-2)[(b,d-2)]$$

with the length-zero term omitted. Its character agrees with that of
$\sigma$ on every block of $\phi_\tau$. This identifies the tempered tail.
Identification of the non-tempered quotient uses additional induction and
duality arguments.
