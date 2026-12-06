# Claim 71.2: the local reduction to a hypersurface

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingCover`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`HypersurfaceCover` records a smooth surjection `X′ → X`, the Cartesian restriction `Y′ → Y`, pullback triples, and a factorization `Y′ ↪ H ↪ X′`. The second arrow defines a smooth divisor; both embeddings are compatible with the marked data. The ambient dimension bound is `n + 1` and the bound for `H` is `n`.

`exists_hypersurfaceCover` constructs this data for a marked closed embedding `j` over a characteristic-zero field, with nonempty `X`, empty boundary, `TX` in `BMOClass (n + 1) 1`, and maximal order of `ker j` at most one; the cover it produces is a surjective coproduct of open immersions. The order bound ensures a nonzero kernel ideal in every stalk. Apply the maximal-contact cover to that ideal: at mark one its maximal-contact ideal is itself, so the hypersurface contains `Y′` scheme-theoretically. The intermediate ideal on `H` is the pushforward of the pulled-back ideal of the marked triple on `Y′`, not the kernel of `Y′ ↪ H`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
