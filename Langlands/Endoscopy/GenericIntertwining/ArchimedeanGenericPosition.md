# Compact generic positions and Jacquet cells

This is a geometric step in the archimedean induction in stages for the comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It separates the choice of a Haar measure from the genericity tests in `GenericCell`.

`GenericPosition B χ g` requires a minimal parabolic pair `B`, a compact element `g` carrying its nilradical subgroup onto the domain `U` of the continuous unitary character `χ`, and nontriviality on some conjugated root exponential for every simple restricted root of `B`.

* `conjugate` replaces `B` by its conjugate by `k` in the maximal compact and `g` by `g k⁻¹`. Minimality follows by pulling a self-adjoint centralizing vector back by the inverse adjoint map. The parabolic conjugation formula transports the radical. The dual of the inverse split equivalence carries positive roots to positive roots and reflects decompositions as sums of two positive roots, so a simple root pulls back to a simple root. The adjoint action carries its witness to a root vector with the same conjugated exponential in `U`.
* `full` takes any given Haar measure on `U`. When `B` is the opposite pair of `P`, `generic_full` proves the generic cell conditions for `P` with this choice.
* `exists_cell` assumes a Borel ambient group, a standard face given by the opposite of `P` relative to `B`, and containment of the opposite radical in the radical of `B`. The inverse image of the opposite radical by conjugation by `g⁻¹` is closed and hence locally compact. The containment puts this subgroup inside `U`. Its Haar measure supplies the cell with long representative `g`. The result makes no comparison of measures on different cells.
