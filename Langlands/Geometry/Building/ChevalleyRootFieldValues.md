# Values in the root fields of a quasi-split group

The trace-one correction is the number \(\mu\) of Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
(2.8.1) and Lemma 2.8.1, printed pp. 110–111 (PDF pp. 141–142).
Construction 6.1.18 uses it with the original normalization of the
valuation, printed pp. 206–207 (PDF pp. 237–238). The quadratic formulas
with this normalization are those of Fact 6.5.1, printed p. 230 (PDF p. 261).

Let \(K/k\) be finite Galois and let \(k_\beta\) be the subfield of \(K\)
fixed by the stabilizer of an absolute root \(\beta\).
`rootFieldMu` takes the supremum of the prolonged values of \(x\in k_\beta\)
such that \(x+\sigma x=1\) for each element \(\sigma\) fixing \(k_\gamma\)
pointwise and acting nontrivially on \(k_\beta\). When the two fields form
a separable quadratic tower,
`rootFieldMu_eq_quadraticMu` identifies this expression with the trace-one
supremum computed inside \(k_\beta\). The proof uses the restriction of
each such \(\sigma\) to the quadratic conjugation, the existence of an
element inducing that conjugation, and compatibility of the prolonged
valuations under field inclusions.

Conjugating stabilizers transports their fixed fields and the trace-one
equations. Invariance of the henselian prolongation under
\(\operatorname{Gal}(K/k)\) then proves `rootFieldMu_smul` and equality of
the real value sets for Galois-conjugate roots. Each value set is a lattice,
and its positive generator is its least positive element, which gives
`henselianValueStep_rootOrbitField_smul`.

For a separable quadratic tower of root fields, the base value lattice has
index one or two in the upper value lattice. The positivity of the upper
step makes equality of the two steps equivalent to index one.
`quadraticChevalleyJumps_rootOrbitFields` uses this equivalence to express
the three adjusted quadratic jump sets using the steps. The full adjusted
set contains zero, so a unitary parameter realizing zero has its second
coordinate of value \(\mu\). This proves `rootFieldMu_mem_valueLattice`.
