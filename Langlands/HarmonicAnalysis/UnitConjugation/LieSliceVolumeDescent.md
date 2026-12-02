# Integration and distribution descent on Lie algebra slices

Let \(B\) be a subalgebra of a finite-dimensional algebra \(A\) over an
ultrametric local field and \(U\) an open subset of \(B\). Assume that at every
\(Y\in U\) the image of the ambient adjoint operator together with \(B\)
spans \(A\). With unit-group Haar on \(A^\times\) and additive Haar on \(U\)
and \(A\), `lieSliceVolumePushforward` gives a linear test pushforward \(P\)
for the map \(p(g,Y)=gYg^{-1}\). Its identity is
\[
  \int_A P(a)(X)f(X)\,dX
     =\int_{A^\times\times U} a(g,Y) f(p(g,Y))\,dg\,dY
\]
for Schwartz–Bruhat tests \(a\) and \(f\).

The proof uses the strict submersion in additive coordinates on the open
unit locus. There the locally constant Jacobian of unit Haar in additive
coordinates is a test multiplier. Inserting that multiplier converts the
additive test pushforward into the identity with the specified source Haar.

Suppose \(U\) is invariant under the units of \(B\), the two additive
measures are conjugation invariant, and the unit-group Haar is also right
invariant. `exists_invariantSliceDistribution` then factors the pullback of a
conjugation-invariant distribution \(D\) as \(D\circ P=dg\otimes T\).
Left translation in the unit coordinate is intertwined with ambient
conjugation by \(p\). Haar tensor factorization gives \(T\). Right
translation by a slice unit and conjugation by its inverse on the slice
leave \(p\) fixed. This symmetry gives conjugation invariance of \(T\).

These are the volume pushforward and descended distribution used in the
first step of Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, AMS, 1999, §6.2, printed p. 39. The volume
pushforward is expressed by the general additive submersion interface and
the distribution descent by Haar tensor factorization.
