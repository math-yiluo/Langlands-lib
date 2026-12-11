# Principal units and the local integrals in the rank-two Weil cover

For the cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …` at a tame finite place:

- `pairing_principalUnit_right`: the Hilbert pairing with a principal unit on the right is trivial.
- `commutator_principalUnit`: an element over the diagonal torus commutes with the lifts of the principal units. This is the hypothesis of the shell evaluation in `KPRankTwoGaussExpansionLocalIntegral`.
- `commutator_diag_unit`: the commutator of an element over `diag(t₀, t₁)` with the lift of `diag(b⁻¹, 1)` is the central element given by the pairing of the entries with `b`. It produces the character values in the shell sums of `KPRankTwoGaussExpansionShellValues`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
