# Restriction of the geometric sums at equal place sets

The application of (9.3) and (9.4) in Arthur, *A stable trace formula III.
Proof of the main theorems*, §9, p. 130, takes $V=S$ and admissible tests.
The orbital and elliptic coefficient recursions come from *A stable trace
formula I. General expansions*, §7, (7.1)–(7.4). Their invariant input on
a part where no places need be added is compared using the equal-level
case of (2.8). This module records exactly which input agreement and
support conditions suffice for using the elliptic recursion in the sums.

`AdmissibleCoefficientRange` selects semisimple parts in systems at the
fixed set $S$. On each selected part the two invariant coordinate vectors
are assumed equal. The selection must be closed under every proper
preimage contributing in either range, with compatible lower coefficients
in both ranges. `Covers` means that whenever an ordinary or extended basis
vector evaluates nontrivially on an admissible test, its part is selected.
These conditions are inputs, including agreement on the whole of each
selected part.

`terms_eq` uses `CoefficientRangeStatement` to propagate the invariant
agreement through the proper auxiliary recursion. It proves equality of
the individual orbital and elliptic summands in all three expansions on
an admissible test. Outside the selected parts the test evaluations vanish.

`CoefficientFamilies.ellipticOnly` puts the elliptic inputs into both slots
of the recursion. This leaves the elliptic index sets unchanged and makes
the orbital summands precisely the elliptic summands. Under `EllipticInputs`
and `CoefficientRecursionStatement`, `ellipticOnly_difference` and
`ellipticOnly_residual` prove the coefficient identities with the empty
unramified unit and the indicators of the elliptic ranges. Inside each
range this follows from the empty product computation. Outside, it follows
from the corresponding support bound. These identities concern the
auxiliary family. Agreement with the original summands uses `terms_eq`.

`AdmissibleParts` is an additional support convention for extending elliptic
inputs by zero. A part either consists entirely of admissible indices or
has zero invariant and lower elliptic inputs. `zero_part` proves that the
endoscopic and residual coordinate vectors vanish in the latter case by
linearity in both input vectors.
