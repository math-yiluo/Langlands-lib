# Parabolics and finite tests in an intermediate Levi

At the end of the proof of Lemma 5.3 of Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées* (Ann. Inst. Fourier 59, 2009, p. 1791), the induction replaces
the ambient group by a Levi \(L\), keeping \(M\) fixed. Lemma 5.4 uses
the same descent. To form the weights in \(L\) one needs a complete
list of parabolics of \(L\) with Levi factor \(M\), together with an
Iwasawa covering for each of them at the inherited compact subgroup.

`LeviParabolicsStatement` states this requirement in the notation of
`LocalVertices`. Assume the Waldspurger bound in the residue field,
with the rank of the character lattice bounded by the given integer,
an invariant Euclidean frame and a transported base position. For
every inherited realization and parabolic `J` as in `FacetFaceAverage`,
there exists a `LocalParabolics J.model J.j`. Thus the list is nonempty,
finite and without repetition of subgroup functors. Its compact subgroup
is the integral subgroup of `J.model`. This is an auxiliary statement
derived from the induction, and this module does not prove it.

The module proves the following reductions.

* Restricting the transport preserves invariance of the frame by
  inclusion of the Levi Weyl groups and equality of descent actions.
  It preserves admissibility by restriction of the position.
* Given `LeviParabolicsStatement`, `LeviBaseStatement`,
  `SubsystemTransportStatement` and `SubsystemLatticeStatement`,
  `Inherited.Parabolic.exists_slice` obtains the restricted transport
  and applies the grade comparison in `descent_of_pieces`. The
  restricted coordinates, inherited special point and list of
  parabolics then give a `Slice`. For two fields with the same
  transported data, `exists_paired_slices` uses uniqueness of the
  restricted transport to identify the two finite grades.
* Given `CommonModelStatement`, `Slice.exists_paired_at` applies it in
  the Levi to obtain one residual model and its two full fixer
  reductions. If the Levi fixer maps into the ambient fixer,
  `Slice.inclusion` packages the resulting inclusion. If membership
  is equivalent and conjugation by \(n^{-1}\) takes the ambient fixer
  onto the translated one, `Slice.leviMass_eq_volume` identifies
  the set measured by `leviMass` with the Levi fixer itself. The
  measures on these two sets agree by definition.
