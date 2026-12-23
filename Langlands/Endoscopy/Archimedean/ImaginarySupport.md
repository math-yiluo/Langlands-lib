# Comparing inducing and spectral support

`PW.Levi.ImaginarySupportStatement` concerns the spectral types of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.3.4, p. 461. There one uses a basis compatible with local
infinitesimal characters and reads support after passing to ambient Weyl
orbits. For comparing with inducing representations, it is useful to
evaluate on another compatible basis and use only unitary twists, as in
the imaginary parameters of IV.1.4, p. 433.

Take a finite family of Levi spaces `Characters` and a linear map
\(\Phi\) into their product of Paley–Wiener spaces. On each Levi take a
second system of `Blocks.Coordinates` indexed by \(J_a\), and assign a
label \(\mu_a(j)\) in a common set \(\Delta\) to each new basis vector.
`Characters.inducing` is the spectrum whose points are triples
\((a,j,w)\), with \(w\) imaginary. It evaluates the linear extension of
\(\Phi\) at that basis vector and parameter and uses \(\mu_a(j)\) as
its discrete label.

For each input and each local character block, some original coordinate
is nonzero somewhere on the complex parameter space if and only if some
new coordinate in that block is nonzero at an imaginary parameter. This
is a consequence of entire continuation from the imaginary axis and
expansion of either basis in the other within each block.

Suppose each \(\mu_a\) has finite fibres and the map from local to ambient
spectral types also has finite fibres for each Levi. There is then a
`CompactTransfer.SupportLink` between `Characters.inducing` and the
original complex coordinate spectrum. Its relation consists exactly of
the pairs of labels carried by the same new basis vector, using the
ambient type of its local block. Finite dimensionality of the blocks
bounds the number of new basis vectors at any fixed local type.

The construction allows any such discrete labelling. In particular it
can be used with the indices of normalized lifts when their inducing
labels have the required finite fibres. The comparison is independent
of a choice of Weyl action on the product.
