# Pinned Levi torus in a semisimple ambient cover

For a Levi in an ambient derived cover, the preimage of the Levi can contain a central torus. This is the convention for the subgroups $L_{\mathrm{sc}}$ in Waldspurger §4.4 used in the sums of §5.4. In that situation finite index of the Levi root lattice in its entire character group need not hold.

`LiePinnedCover` takes a closed subgroup $M$ of a semisimple group $C$ and a central isogeny $\pi:C\to N$ with $N$ adjoint. It records a map of pinned tori over the ground field inducing the given composite $M\to C\to N$ on geometric tori, and a Galois-stable choice of ambient simple roots restricting to the source simple roots. These conditions concern the tori and simple roots. They do not by themselves assert equality with a specified cocharacter centralizer.

`injective` applies `IsCentralIsogeny.cocharacterMapInt_injective_of_square` after base change, using the composite of the closed torus inclusion and the closed subgroup inclusion. Thus the torus map detects the full geometric cocharacter lattice. `levi` supplies [`LiePinnedCoverLevi`](LiePinnedCoverLevi.md) by the cocharacter criterion, allowing the ambient triviality argument in `pin_eq_one` to apply to this source.
