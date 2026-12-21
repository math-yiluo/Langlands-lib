# Split block rows with orientations

`EndoscopicWeyl.Oriented.SignStatement` states the signed coefficient
identity for an ordered pair of factors, allowing the even signed
permutation group on either side or in the ambient group. This is a
combinatorial version of the coefficient calculation of Hiraga,
*On functoriality of Zelevinski involutions* (2004), (1.1), and Xu,
*On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)* (2017), Appendix A, Proposition A.1. See also the
explanation of split dimension signs in `EndoscopicWeylSigns`.

## Coordinates

The Boolean flags \(d,d_+,d_-\) select the split type \(D\) convention
when true. Otherwise the corresponding group has the ordinary signed
permutation convention. Each parabolic has a list of positive block sizes
of sum at most its rank and an orientation bit. **All lists in this
module run backwards**, so the terminal block comes first. The dimension
is the length.

The type \(D\) rule reflects the two terminal nodes of the split even
orthogonal diagram. With \(m\) residual coordinates, the choices are

* \(m\ge 2\), one parabolic for the list,
* \(m=0\), two orientations if the terminal block has size at least two,
  one otherwise.

The split rank-one torus left by \(m=1\) is counted as a singleton
block, giving the last case with a single orientation. The empty list
at rank zero also has a single orientation. The ordinary convention
allows all residual ranks and always uses the false bit.

An entry in a row specifies an ordered target, lifts of the two target
parabolics and a decomposition of each ambient block into a pair. Deleting
the zero parts on each side must recover the two lifted lists. Normally a
lift uses the full list and carries the parabolic's bit. For a saturated
type \(D\) list with terminal singleton, use the whole list with either
bit or delete the singleton and use `none`. This models the two possible
signs on that coordinate when used, and its retention as a residual
coordinate when unused. When the ambient flag is true and the ambient
list is saturated, the ambient bit must be the exclusive or of the two
bits. This models the even parity constraint on sign changes. Otherwise
the ambient bit is false.

## Assertion and scope

Suppose \(r_++r_-\le r\). For a type \(D\) ambient group assume also
that either both factors use type \(D\) and \(r_++r_-=r\), or the rank
gap is at least two. The latter allows two nonsplit even factors. For
each ordered target pair \((b,c)\), the sum of \((-1)^{\ell(a)}\)
over all entries above it, including their ambient parabolic \(a\), is
\((-1)^{\ell(b)+\ell(c)}\).

The orientation rules are an explicit coordinate model motivated by the
split even orthogonal Weyl group. The formal statement concerns the
finite rows just defined. It includes no identification with the Weyl
classes of a given endoscopic datum, test functions or transfer factors.
