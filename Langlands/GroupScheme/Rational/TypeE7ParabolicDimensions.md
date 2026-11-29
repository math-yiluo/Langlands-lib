# Lie dimensions of split E₇ and its parabolic omitting the final vertex

`typeE7ParabolicDimensions` applies over any field to an affine, locally finite-type,
simply connected group with a split pinning whose based Cartan matrix is
`CartanMatrix.E 7`. It gives ambient Lie dimension 133 and a cocharacter of the
pinned torus pairing to two with the simple root numbered 6 and to zero with the
other six simple roots. The associated dynamic parabolic has Lie dimension 106.
The nonnegative pairings make it the standard parabolic omitting vertex 6, with
the first six vertices forming the E₆ diagram.

The proof identifies the roots of the pinning with the 126 integral coefficient
vectors in `E7Casimir.rootCoeff`. The reflection certificates give existence in
both directions, and simple-root linear independence distinguishes the listed
vectors. The simple coroot basis gives torus dimension seven, and each root
contributes one to the ambient Lie dimension. The last column of
`E7_columnMatrix` gives the cocharacter. Its pairing with a root is twice that
root's last simple-root coefficient. A finite calculation counts 27 negative
last coefficients. `SplitPinning.dimension_parabolic_add_card_negative` gives
the corresponding codimension in the Lie algebra, so the parabolic dimension
is \(133-27=106\).

These are the E₇ dimensions used in the cubic parabolic-intersection argument
of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8,
Lemma 6.32, printed p. 380 (PDF p. 390). [Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
