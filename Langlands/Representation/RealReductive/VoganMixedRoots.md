# The mixed parabolic and the compact-first chamber

`aligned_mixedMap_range` identifies the Lie image of real induction in the
theta-stable Levi followed by theta-stable induction. For the aligned pair
with theta-stable data, this image is the sum of the complex Cartan and the
root spaces positive in the compact-first chamber.

This calculation is an internal step in the comparison of the two induction
procedures in D. Vogan, *Representations of Real Reductive Lie Groups*
(1981), Theorem 6.6.15, printed pp. 420–421. The choice of refining
parabolic follows Definition 6.6.13, printed p. 419.

The calculation derives from the projection description of `mixedMap`,
`HasRootGeometry` for the parabolic of the compact weight, and the split
eigenvalue calculation in `VoganSplitNilradical`.

* `mixedRadical` adds the ambient theta-stable nilradical to the image of
  the complexified nilradical of the real pair in the Levi. The section of
  the projection and the nilradical inclusion put both summands in the image.
  The Cartan source lifts the velocities of compact one-parameter groups,
  and the split vectors lift directly. These directions span the Cartan.
  Conversely, separate the theta-stable nilradical and test the remaining
  real parabolic on its zero Levi, split part and nilradical. The zero Levi
  and split directions map into the Cartan. This proves `mixedMap_range`.
* `mixedRadical_eq` uses the sign of the compact degree to describe the
  theta-stable nilradical and its vanishing to describe the Levi. The
  aligned regular element gives the same split degree in both Lie algebras.
  The second summand therefore selects the split-positive roots of compact
  degree zero. Taking the union yields exactly the compact-first chamber.
