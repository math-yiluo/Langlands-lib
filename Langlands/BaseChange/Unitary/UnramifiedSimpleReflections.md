# Simple reflections in unramified coordinates

`UnramifiedSimpleReflections` states three properties of the root data of a
rational Borel and root model. The indices are the positive nonmultipliable
relative roots. Simplicity means indecomposability as a sum of two roots on
this list. A root belongs to `R.inversions w` when precomposition with the
lattice action of the inverse of `w` gives a negative root.

* A simple reflection has just its own index as an inversion.
* Every nonidentity Weyl element has a simple inversion.
* For any index \(i\) there are a simple index \(j\) and a Weyl element \(w\)
  with \(\alpha_j(w\tau)=\alpha_i(\tau)\) for all lattice elements \(\tau\),
  \(w\alpha_i^\vee=\alpha_j^\vee\) and \(ws_iw^{-1}=s_j\).

These are derived forms of the positive-root and descent properties of the
relative Weyl group in `RelativeWeylCoxeterStatement`, expressed using the
coordinate action of `RootData`. On a ray containing both a root and its
double, the inversion formula in that statement counts the shorter root,
whereas the unramified coordinates index the longer one. The sign of a root
under the action is the same for both choices. The conjugacy assertion records
the transport of the coroot as well, since it is the lattice value used to
evaluate unramified characters in the rank-one integral.
