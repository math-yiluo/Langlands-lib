# Paired cancellations among actual discrete subspaces

`HasPairedCancellation` concerns a fixed centre, a source, two finite
places $b,w$, and a set of subspaces $\mathcal B$. It asks for an indexed
family in $\mathcal B$ of genuine discrete representations with the
prescribed central action. The indexing permits repetitions. Three sets
of indices $B,W,J$ are specified. Each index in them fails the local
lift precisely at $b$, precisely at $w$, or precisely at both,
respectively. The definition does not require exhaustive lists. One
index $i\in B$ and one $j\in W$ must also have an elliptic star value
at the failed place. This additional condition applies to these witnesses.

Choose local splittings and Haar measures as in the definition. Use the
isotypic characters $\chi_k,\psi_k$ at $b,w$. The comparison characters
are $\chi_j,\psi_i$, each from a witness that matches at the place
in question. The last requirement is `HasKPPairedTrace` on elliptic
powers. Thus, for example, for $y$ supported on elliptic powers at $b$
and **every** $t$ at $w$,

$$
\sum_{k\in J}\chi_k(y)\psi_k(t)=-\chi_j(y)\sum_{k\in W}\psi_k(t).
$$

There is also the transposed identity. Each sum has finitely many
nonzero terms per allowed test or test pair. On elliptic powers both
single sums are proportional to the respective comparison characters
with the same nonzero factor by `HasKPPairedTrace.common_scalar`.

`HasCommonEllipticComparisons.pairedCancellation` derives this condition
if the common comparisons hold for a finite set, the two places admit
the required free transfers and have essentially square-integrable
source components, and the family contains no full lift. The proof uses
`globalLift_iff_target_equiv` inside the finite set and the outside
lift hypothesis elsewhere. This identifies the three index sets by
matching of local models. Selection on detecting tests supplies $i,j$.
Nonzero trace on elliptic powers gives each required star value.
`kpIsotypicCharacter_eq` identifies the traces, and equivariance identifies
those at the opposite places with the target characters. Apply
`kpMixedCancellation` in both orders. Swapping $b,w$ preserves $J$.

`HasUniqueFiniteLift.no_pairedCancellation` uses just $j$. If the
auxiliary places $a,b$ have discrete series sources and differ from $w$,
this witness is a weak lift elliptic at $a,b$. Uniqueness would identify
it with the full lift, contradicting its failure at $w$. These deductions
use the indicated comparison or uniqueness hypotheses.
