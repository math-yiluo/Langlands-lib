# Compatibility of the signed chart with the lifted action and Haar measure

`Langlands.Endoscopy.CoTempered.OrderedConjugationStatement` is an internal
change of variables for the twisted Levi identity of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §1.10, pp. 30–31. It adapts the signed
cycles of `Tempered.SignedCyclesStatement` to the entries of an inducing
model indexed by the packet labels.

For every Weyl element `w` of the presentation there are coordinates `C`
satisfying `OrderedProduct.Cycles`. Positions follow the inverse permutation,
labels stay constant, and the total sign is the sum of the flips. Write
$c_k$ for the change at position $k$ and $b_k$ for the flip there. Starting
with $c_0=0$, one has $b_k+c_{k+1}=c_k$ away from the last position. At the
last position the next change is $c_0$ and the right side is $c_k$ plus the
total sign. All signs lie in $\mathbf Z/2$.

Assume the countability in `R.LeviFactors`, signed lifts for `U` and
involutivity of its group automorphisms on the occurring labels. Let `T`
be cycle blocks for `U` and `w` with these coordinate properties. Every
homeomorphism `e` satisfying `OrderedProduct.Reads` preserves multiplication
and takes the product of the `T.X` Haar measures to the original GL product
Haar measure. In addition the chosen lift acts on `(e z, h)` by applying
`T.η` to each block of `z` before `e`, leaving `h` unchanged. This identifies
the group action used by the orbital integrals. Existence of the block
transfer data and the spectral normalization are separate inputs.
