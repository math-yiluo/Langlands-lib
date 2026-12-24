# Opposite induction on rational terminal quotients

`rationalTerminalInduction` specializes the rational Aubert isomorphism
for opposite induction to terminal quotients. It assumes the rational
exactness and opposite induction statements. Let the ambient and Levi
root counts be `r` and `s`. For finite length inducing data, assume the
ambient induced representation has homology concentrated at `d`, with
`t = r - d`, `d = r - t` and `l = s - t`. The ambient terminal quotient
in degree `d` is isomorphic to opposite induction of the Levi terminal
quotient in degree `l`. The latter quotient is formed on the Levi scheme
and carried back to the Levi subgroup by the rational point isomorphism.

The rank transfer `rationalInducingRank` uses first adjointness. The
identity on the induced object gives a map from its standard Jacquet
module to the inducing object. On quotient generators this is evaluation
at the identity, which is surjective by compact local sections and
continuity of the standard projection. Pullback along the Levi group
isomorphism keeps this surjection. The rank theorem for standard Jacquet
modules and transitivity of subquotients give rank `t` for the inducing
object whenever the induced object has rank `t`.

For the terminal comparison, finite length passes to induction. The
homology criterion of `RationalHomologyRank` gives the ambient rank, and
rank transfer gives the Levi rank. On each side `terminalIsoAubertOfRank`
evaluates the inverse of the rank comparison isomorphism. Composing the
ambient comparison, the assumed opposite induction isomorphism, and the
induced inverse Levi comparison gives the stated isomorphism.
