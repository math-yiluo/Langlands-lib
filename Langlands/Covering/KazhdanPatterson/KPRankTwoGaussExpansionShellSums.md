# Shell integrals at a finite place as sums over global representatives

The Gauss sums of Kazhdan–Patterson are sums over global representatives of residue classes. This module rewrites a shell integral at a finite place `v ∉ S` as such a sum.

- `denseRange_algebraMap`: `K` is dense in its completion at a finite place.
- `ord_algebraMap_residueLift`: the chosen representatives `residueLift` of the units modulo `𝔭^e`, in the ring of `S`-integers, are units at `v`. `le_ord_algebraMap_sub_of_mk_eq` and `mk_eq_of_le_ord_algebraMap_sub` relate congruence modulo `valIdeal` to the order of the difference.
- `setIntegral_ordShell_eq_unitSum`: if `f` is invariant on the shell of order `k` under translation by the lattice of order `k + e`, and `t₀ ∈ K` has order `k`, then the integral of `f` over the shell is the volume of that lattice times the sum of `f(t₀ d)` over the representatives `d` of the units of `R[S]` modulo `valIdeal S v _ e`. The sum is `unitSum` of the Library's `KPRankTwoGaussPrimeUnitSums`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
