# Local orbits of spherical cusp forms

For a cuspidal operator realization $T$, `cuspidalLocalOrbit T v g` sends a vector $x$ to the function $h\mapsto x(g\,\iota_v(h))$, where insertion at the finite place $v$ acts by finite adelic right translation.

Let $P$ be a cuspidal spectral presentation of $T$. When its component at $v$ is irreducible, `CuspidalSpectralPresentation.separating_localComponent` shows that intertwining maps from the local action on $T$ to this component separate vectors. Indeed, `localComponent_le_full` embeds the nonzero component into the full realization, so its isotypic part is nonzero. Full irreducibility and `OperatorRealization.isotypicPart_eq_top_of_ne_bot` make this part the entire space. The result follows from `hasSeparatingIntertwiners_of_isotypicPart_eq_top`.

If the component is also admissible and the place lies outside the exceptional set of $P$, `CuspidalSpectralPresentation.isSphericalHeckeEigenfunction_localOrbit` proves the local Hecke equation with the spectrum of $P$ for every $g$ and every $x$ fixed by the local integral group. Point evaluation after the local action gives exactly the displayed function. Apply `isSphericalHeckeEigenfunction_of_separating` to this evaluation functional using `P.hasSpectrum` and the smoothness of the local action.
