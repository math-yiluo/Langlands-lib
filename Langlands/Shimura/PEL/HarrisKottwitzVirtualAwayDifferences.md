# Local polarization differences away from the residue characteristic

`HarrisKottwitzVirtualAwayDifferencesStatement` isolates the away component of `VirtualReference.Differences` for the regular case of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1, pp. 439–440.

Fix Harris signature charts and a virtual reference at a place above $p$, with the away scalar comparison and the transition compatibility for Weil pairings. Suppose the algebra is division, the rational entry of the triple is regular, and the away entry has matching components. Then there are self-adjoint units $b_w$ in the field generated over the centre by the rational entry, equal to one outside a finite set of away places, for which the reference matches the prescribed away entry after changing the polarization by $\rho(b_w)$ at each $w$.

The match uses a single adelic frame and a single twist coordinate as in `VirtualDatum.MatchesAway`. The auxiliary field of the triple can be any field over the rationals. The product obstruction and the comparison at $p$ are separate conditions in virtual correction.
