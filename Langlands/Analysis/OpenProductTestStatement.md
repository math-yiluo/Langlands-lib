# Normalizing a test on an open product

Let `j` be an open embedding of groups from `H × L` into `E` with `L` compact and `H` locally compact. All three groups are Hausdorff and second countable, and the given Haar measures on `H` and `E` are Borel measures.

`OpenProductTestStatement` asserts that there is a single positive real scale factor for all continuous compactly supported complex functions `f` on `H`. The extension `k` to `E` equals the scaled `f` of the first coordinate in the image of `j` and vanishes elsewhere. It is continuous, compactly supported and invariant on both sides under the image of `L`.

If a function `u` from `E` to a complex Banach space is independent of the second coordinate on the image of `j`, the integral of `k x • u x` on `E` equals the integral of `f a • u (j (a, 1))` on `H`. The equality uses the total Bochner integral convention in Lean and asserts no integrability for arbitrary `u`.

This is a consequence of uniqueness of Haar measure and integration on a product with a probability space. In particular it applies to orbit maps of vectors fixed by the compact factor.
