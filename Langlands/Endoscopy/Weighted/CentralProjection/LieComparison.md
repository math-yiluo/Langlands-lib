# The weighted Lie class sums at one stage of central projection

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.7,
pp. 157–158, first compares the functions \(r\) for the trivial Levi
datum. `LieComparisonStatement` is a conditional version of that
calculation. The hypothesis on the two unit tests is essential for
this argument.

`LieSide` packages a rational group acting on a space \(A\), a
geometric Levi orbit with finitely many rational classes, and quotient
measures for the ambient stabilizers of their representatives. It also
includes Iwasawa data for the Levi, a projection of logarithmic heights
to a relative real vector space, and an additive Haar measure on that
space. For a finite-dimensional Lie algebra \(A\) over a nonarchimedean
local field, `value` is `lieClassSum` with coefficient one, the
indicator of the specified set, and the projected vertices translated
by a common vertex. Thus each integral on the stabilizer quotient
includes its own square root of the absolute discriminant, as on p. 139.

Write \(j:H\to G\) for the covering map, \(d:B\to A\) for a Lie
homomorphism, and \(f(b)=z+d(b)\). `Comparison` requires the following
data.

* The group map is continuous with the prescribed Levi preimage and
  generation modulo the cover. The geometric orbits are related by
  `StableModel.Projection` for \(f\), and `StableModel.Regular` places
  the geometric centralizer in the ambient Levi.
* The vector \(z\) is central and fixed by the image of \(H\). The
  image of \(d\) spans modulo the centre. It intertwines the actions,
  and the ambient action is by Lie automorphisms.
* The parabolic projections are compatible with the Levi morphism.
  Dual character restriction intertwines the two relative projections
  via a real linear equivalence carrying one real Haar measure to
  the other.

Assume also normality of the image of \(j\), continuity of the ambient
action, closedness of the ambient representative orbits in a locally
compact Hausdorff space, and `MatchingMeasures`. The latter supplies
`MatchedHaar` at pairs of rational representatives related by a Levi
element, once their stabilizers have been identified. In particular the
local ambient and stabilizer volumes have a common factor.

If \(U\subseteq A\) is compact open and \(f^{-1}(U)=U'\), then the two
values for \(U\) and \(U'\) agree. This permits each ambient rational
class to split into several covering classes. The statement does not
infer the unit condition merely from regularity.
