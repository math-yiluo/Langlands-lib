# Proof of the even-degree comparison for regular virtual correction

`harrisKottwitzRegularVirtualEvenComparison` proves
`HarrisKottwitzRegularVirtualEvenComparisonStatement`. It implements the parity
comparison needed for the product obstruction of Kottwitz, *Points on some
Shimura varieties over finite fields* (1992), Lemma 15.2, pp. 425–429, in the
setting of Lemma 18.1, pp. 439–440.

Fix the supplied reference $Z$. The residue closure is algebraically closed of
characteristic $p$, so `VirtualDieudonne.exists_coherentSource` gives a finite
source with a coherent dual. Use its realization $\Delta$ throughout. Coherence
provides the alternating frame for the polarization of $Z$. The initial
comparison for $Z$ gives a Frobenius frame by `nonempty_frame`. Applying
`VirtualReference.exists_atP_pairedFrame` with the multiplier valuation from
the cocharacter produces a rational change $b_p$ and a paired frame $q$.

The virtual reference conditions follow from the admissibility data, with
$\delta$ itself witnessing the lattice and norm clause. Apply
`VirtualReference.exists_normComparison` to $q$ using the geometric period
index theorem `VirtualCMModel.exists_geometricPeriod_index`. In even degree
this supplies a change $b_0$, a rational away frame for $b_0$ and the relation

$$N_p(b_p)\iff (N_p(b_0)\iff N_\infty(b_0)),$$

where $N_v$ denotes `EvenAt L` with scalar one at $v$. Finally the Weil duality
of the tower turns the same $q$ into `MatchesAtP` for $\Delta$ and $b_p$.
