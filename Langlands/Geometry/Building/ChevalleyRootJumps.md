# Adjusted Chevalley jump sets in quadratic root coordinates

`QuadraticChevalleyJumpsStatement` gives the type R2 formulas in Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Fact 6.5.1, printed p. 230
(PDF p. 261). The retained source is `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The depth and shift conventions are (2.8.1), (3.2.3)–(3.2.6), and Constructions
6.1.17–6.1.18, printed pp. 111, 149–150 and 205–206 (PDF pp. 142, 180–181 and
236–237). The 1 November 2024 corrections, `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
p. 32, leave these formulas unchanged.

The coordinate fields are a separable quadratic extension `L/E`. The real
values on `L` and on `E` embedded in `L` have positive generators `step` and
`e * step`, respectively. In a root-field application `step` is the number
\(v_a\) and `e` is the relative ramification index. The equality of value
lattices for index one applies with arbitrary residue fields. The valuation
is invariant under the quadratic conjugation.

The shift is the trace-one value `SU3Root.mu E L ω`. The full multipliable
root depths come from `Parameters.depthA`, which is half the value of the
second coordinate. `adjustedQuotientJumpValues` shifts the jumps of the
filtration modulo the actual central subgroup by \(-\mu/2\).
`adjustedDoubleJumpValues` shifts the jumps of that subgroup by \(-\mu\).
The statement gives the full multipliable lattice \((v_a/2)\mathbf Z\), the
quotient lattice \(v_a\mathbf Z\), and the double-root set \(v_a\mathbf Z\)
for index one or \(v_a(2\mathbf Z+1)\) for index two.
