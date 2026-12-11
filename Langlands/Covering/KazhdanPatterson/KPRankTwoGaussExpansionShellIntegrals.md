# Shell decompositions of the rank-two Jacquet integrals over a nonarchimedean local field

This module works over an arbitrary nonarchimedean local field `F` with the `FML` lattices `FML.lattice F k` (the elements of order at least `k`) and shells `FML.ordShell F k` (the elements of order exactly `k`) of the Library's `KPTameShellIntegrals`. It evaluates integrals of the form `∫ ψ(-x) Φ(x) dx` by cutting `F` into a lattice and the shells outside it, which is how the local integrals of Lemma II.3.4 of Kazhdan–Patterson are computed.

- `ord_add_eq_of_lt` and `add_mem_ordShell_iff`: translation by an element of larger order preserves a shell.
- `setIntegral_ordShell_eq_zero_of_translate`: a shell integral of a function that is multiplied by a constant `≠ 1` under a translation preserving the shell vanishes. `setIntegral_ordShell_addChar_eq_zero`: shells of large order against `ψ(-X y)` vanish.
- `piece`, `iUnion_piece`, `pairwise_disjoint_piece` and `measurableSet_piece`: the lattice of order `l` followed by the shells of orders `l - 1, l - 2, …` partition `F`. `integrable_and_integral_eq_lattice_add_tsum` gives the corresponding decomposition of an integral under absolute summability of the shell integrals.
- `continuous_of_add_lattice` and `continuous_of_shells`: functions invariant under lattice translations, on the lattice and on each shell, are continuous.
- `integrable_and_integral_eq_of_shells`: for `ψ` trivial on the integers and nontrivial on the lattice of order `-1`, and `Φ` constant equal to `c₀` on the lattice of order `l` and invariant on each shell of order `k < l` under the lattice of order `k + 1`, the function `ψ(-x) Φ(x)` is integrable, and its integral is `c₀ vol(𝔭^l)` (when `l ≥ 0`) plus the shell integrals of orders `-1, …, l - 1`.
- `shellPiece` and `integral_eq_tsum_shellPiece` write the same evaluation as a sum over all degrees `k ≥ 0`: the lattice term at `k = 0` and the shell of order `l - k` at `k ≥ 1`.
- `lattice_eq_preimage` and `measureReal_lattice`: `vol(𝔭^a) = q^(b - a) vol(𝔭^b)` for an additive Haar measure.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
