# Preimages of the charts of an affine open cover

For a morphism of schemes \(a\colon P\to Z\) and an affine open cover \(W\)
of \(Z\), `coverPreimages a W` is the family of opens
\(i\mapsto a^{-1}(W_i)\) of \(P\), indexed by the charts of \(W\), where
\(W_i\) is `coverOpens W i`, the image of the \(i\)-th affine chart.

For a fibre product \(X\times_S Y\) over an affine scheme \(S\), the
intersection of the inverse images of an affine chart of \(X\) and an affine
chart of \(Y\) under the two projections is the corresponding affine chart of
the product. Applying `coverPreimages` to each projection gives the two
indexed families whose pairwise intersections are these charts.
