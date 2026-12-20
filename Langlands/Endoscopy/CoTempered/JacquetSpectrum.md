# Full derivatives on a spectrum of tempered labels

`JacquetCriterionStatement` expresses the positive-multiplicity part of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem C.4.3, pp. 174–175, in the coordinates of
`DerivativeSystem.Criterion`. The block length is $d=2x+1$ and $d\ge 2$.
The statement assumes a realization of the top packet calculation at each
present block of this size. At smaller lengths it assumes separately that
component generator values square to one.

## Normalization

`JacquetSpectrum` embeds the tempered labels in a set of labels for the ambient
Jacquet calculation. It also records their block multisets and generator
values. In the application the ambient set ranges over irreducibles at all
ranks. The operators act on finite multiplicity functions with natural
coefficients. Following the divided derivative convention in §C.2, `single`
returns a tempered label exactly when the undivided power at order $k$ is
$k!$ copies of that label. The proof of `single_eq_some_iff` uses the nonzero
factorial and injectivity of the embedding to show uniqueness. A zero power
therefore gives `none`. In general a nonzero power with several constituents
also gives `none`.

`system` extracts at the multiplicity $m$ of the marked block. `prev` uses
$m-1$, with natural subtraction, for the odd case of C.4.4. No conclusion
about the latter power is part of `JacquetCriterionStatement`.

## Packet realization

`Top` supplies the source occurrence, the target packet labels and their
identifications with the ambient labels, parameters and generator values.
`JordanShortening` keeps track of individual occurrences even when several
blocks have the same label. `DerivativeRank` controls the rank of the power
and `TopPacketDerivative` supplies the packet identities.

`Top.power_zero_iff` transfers the exceptional character test along the source
identification. `Top.single_iff` reads the nonzero divided coefficient at a
specified singleton, uses the packet occurrence criterion to recover the
character, and uses the packet power formula for the converse. In the
nonzero case the unique packet member thus yields a tempered singleton
(`Top.of_nonzero`). This proves `Top.none_iff` for the full derivative.

The proposed criterion says that vanishing occurs precisely for unequal
values at the marked and present lower block, or for value $-1$ at $d=2$.
A nonzero derivative lowers all marked blocks by two, deleting them at
$d=2$. It transports their generator value to the lower block when present
after shortening and preserves the values on all other source blocks.
