# Pinned matrices in splitting coordinates

`SplitFrame` relates a `ClassicalTits.Frame` to the matrix realization
of a real reductive group. For the coefficient embedding \(\iota\) and
invertible matrix \(B\) the relation is
\[
   \iota(g) B = B\,\mathrm{read}(g).
\]
Injectivity of the embedding and cancellation of \(B\) give
`faithful`. The split matrices have integral diagonal entries, so the
embedding takes them to the same matrices over the new field.
`Respects L` means that \(B\) commutes with these matrices for the
split central cocharacters of \(L\).

Suppose the reading of a representative is the pinned matrix of a
valid signed permutation sending the source centre into the target
centre. `acts` proves the required intertwining relation on their
differentials whenever the basis respects both centres. The proof
extends scalars, multiplies on the right by \(B\), and applies the
pinned matrix identity from `ArchimedeanRootTransport`.

The original matrix reading gives `direct` and respects every centre.
For the nonsplit real even orthogonal group `nonsplit` uses the complex
isotropic basis of `ClassicalForm.EvenLift`. If descent changes the
last sign, every invariant central cocharacter has last coordinate
zero. The two middle diagonal entries therefore vanish. The basis can
mix only these two positions, which proves `nonsplit_respects`.
