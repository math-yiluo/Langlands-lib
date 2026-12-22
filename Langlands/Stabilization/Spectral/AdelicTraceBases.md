# Three trace bases of a fixed adelic part

`AdelicTraceBasesStatement` gives a conditional form of the lemma and remark
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.4, pp. 1209–1211. It combines the two coordinate comparisons
in `TraceBasis` and `OrthogonalTraceBasis` with the actual condition (iv) of
`AdelicSemiFinite`.

Fix $V$ containing the ramified set, $\nu$ and $c^V$. The index set
`AdelicSpectrum.labelSet` consists of the irreducibles of the given spectrum
with this pair. Restricting coefficients to it identifies finiteness on every
pair of displayed compact types with the corresponding clause of (iv).
The trace sum over this subtype equals the sum on the full index set with
the projected coefficients `part`. These two assertions use no basis data.

The remaining assertions take as input the following local information.

* A finite coordinate isomorphism from the irreducibles at this pair to
  standard modules represents the irreducible traces on every adelic test.
  Both directions respect common blocks, intended as Bernstein components.
  Each type sees finitely many blocks, and each block is detected by finitely
  many types, in the sense of `TraceBasis.Blocks`.
* `P` and `Q` are orthogonal algebraic bases in a complex inner product
  space, intended for the simple elliptic and endoscopic bases before
  induction. `L f` evaluates the induced trace on the adelic test `f`.
  Simultaneous twists preserve the zero pattern of cross pairings, each
  orbit in either basis admits a common detecting type, and only finitely
  many standard orbits are visible per type. These are sufficient uniformity
  hypotheses for passing from individual columns to infinite families.

Each adjacent change, in either direction, has finite sums in each coordinate
on families satisfying (iv), preserves this finiteness condition, is inverted
by the opposite change, and preserves the trace on **every** adelic test.
Thus for a family satisfying `FiniteAtLabel` the double change gives
endoscopic coordinates with the original projected trace and an explicit
inverse. The assertion concerns the indicated spectrum and supplied bases.
It does not construct the local bases or establish the twist hypotheses.

Finally take labels such as the Levi conjugacy classes together with their
central characters. Suppose nonzero cross pairings preserve labels and there
are only finitely many visible standard indices at fixed type and label.
Then in both orthogonal bases (iv) is equivalent to finiteness of the image
of the visible support under the label map on every type. This concerns the
individual nonzero terms visible on the test space, before any cancellation.
