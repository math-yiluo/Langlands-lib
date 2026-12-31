# Detecting stability at fixed central character

The support restriction (sb) in Arthur, *A stable trace formula III.
Proof of the main theorems*, §5, p. 73, concerns transforms with a
prescribed central character. The following criterion works directly
on `C.compactTests`, the corresponding tests compact modulo the central
subgroup. This distinction matters because the spectral rows in
`SourceTori` already come from virtual characters with that central
character. Approximation on arbitrary Schwartz–Bruhat tests could impose
additional conditions on other central characters.

`SourceCentralSpectrum` requires each row with label outside `t` to
agree on the compact representatives with a stable distribution. It
requires the regular stable orbital evaluations on those representatives
to lie in the pointwise closure of the span of the same spectral rows
on `C.compactTests`. The approximation condition does not require the
corresponding identity for every ordinary test. `pointwiseSpan_comp`
shows that approximation passes through precomposition with a linear
map. Indeed precomposition is continuous for pointwise convergence and
carries the original linear span into the span of the pullbacks. Applying
this to the representative map proves `SourceStableSpectrum.central`.

`SourceCentralSpectrum.support` identifies the stable kernel with support
on `t`. Stability gives one inclusion and evaluation of the approximations
at a fixed test gives the other. At a single free height, intersection with
the window on `s` gives the window on `s ∩ t`. Restriction of the orbital
sums along the inclusion of `sourceSupported` commutes with the finite
sums over rational representatives, giving `part_null`. Finally
`SourceTori.centralNullCover` uses `partCover` for this intersection. The
hypothesis on the remainder and the density and stability conditions for
particular spectral coordinates remain explicit.
