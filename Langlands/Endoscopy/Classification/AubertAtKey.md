# Aubert character identities localized to one key

This internal refinement of the [finite Aubert calculation](LocalAubertProof.md)
separates its inputs at the ambient key, the exchanged tempered key and
the two factors at each representative. It concerns the calculation in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Proposition 5.1.2 and Theorem
5.4.1. The duality, sign, assignment and transfer data are hypotheses.

## Assignment and the exchanged source

Fix an [Aubert row](LocalAubert.md) with parameter $P$. Let $c(s)$ be
its correction character and $P_+(s),P_-(s)$ its two ordered parts.
`prescribed_of_assignment` transfers the pairing via the assignment
equivalence. Since $c(s)^2=1$ and

$$c(s)\beta(P)=\beta(P_+(s))\beta(P_-(s)),$$

the multiplier on the old pairing equals the ratio of the ambient sign
to the product of the two signs. Each sign is a power of $-1$, so division
is valid. `free_of_assignment` takes multiplicity one at the exchanged key,
uses injectivity of duality via `packet_free` and transports injectivity of
labels along the occurrence equivalence.

## Connected values and the ordered comparison

`SideIdentity` asserts that the connected value on a given factor is
its virtual sum times the sign of the **untwisted** multiset. `sideIdentity`
proves this by transporting tests along the factor identification, applying
the connected-value formula at the factor key and using `beta_factor` at
the ambient key. The side computation takes assignment, sign and virtual
identities locally at that side, with the ambient sign and virtual identities.

`character_at` uses the ambient assignment and sign calculations, the
presentation, normalized principal transfer, ordered transfer and the two
`SideIdentity` inputs for each representative. The connected-value formula
gives the principal relation. For the second relation, multiply the two
side formulas, group the signs, then use the displayed identity and the
ordered transfer of the virtual sum. The pairing takes values in $\{1,-1\}$
since the component group has exponent two.

`at_key` specializes to family-wide assignment, sign and virtual hypotheses.
The family may extend to any degree bound containing this key and its
chosen ordered factors. For the multiplicity conclusion only the exchanged
tempered packet must have injective labels. No matrix-coefficient bound
on tempered representations enters this calculation.
