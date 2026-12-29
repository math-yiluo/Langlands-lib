# Normalizing both bases of an ordinary Jordan slice

`MeasuredBlock` gives a local criterion for the ordinary Jordan basis
construction in Arthur, *A stable trace formula II. Global descent formulas*,
§1, pp. 11–16. It uses the measures and regular normalizations of
*A stable trace formula I. General expansions*, §1, (1.4) and (1.6).
The criterion and the uniqueness of the ambient rescaling are derived
properties of these coordinates.

Fix ordinary germ transport \(R\) from a descendant with basis \(D\)
to a group with basis \(A\). Fix a part \(p\) and a semisimple class
\(c\) represented by the semisimple lift of the slice. The hypotheses
are as follows.

* The descendant tests are closed under inner conjugation at the
  chosen component tuple. On a list of local unipotent representatives
  there are orbital ratios for \(D\). On nonorbital unipotent coordinates
  require `PositiveTranslates`, the pullback relation up to scalars
  with positive real part when a label returns to itself.
* `TestSpan` requires finite detection of each coordinate on matching
  tests in both directions. The finite sets can vary with the coordinate.
* Every ambient orbit in the block has a `LocalOrbitalMatch`. For the
  specified matches on regular classes the ambient ratio equals the
  descendant ratio times the integral comparison factor.

`lift_tests` obtains all lifted conjugates of a test from the inner
closure assumption. The component mean supplied by germ transport
already uses one lift per component. Two lifts differ by an element
of the kernel, whose action on tests is inner after height correction.

`normalize` first chooses a rescaling \(s\) supported on the unipotent
coordinates of the specified descendant component tuple. The choice
preserves regular labels and the identity orbit and makes the basis
compatible with conjugation. For **each** such choice there is a
unique rescaling \(w\) supported on the ambient orbital labels of
\((p,c)\) that fixes regular labels and gives `BlockInput`. This input
constructs the ordinary Jordan basis by `BlockInput.installed`.
The span is unchanged because \(s\) acts by units. A match at a
regular ambient label uses the identity orbit on the descendant by
`LocalOrbitalMatch.identity_of_regular`, so its normalization is
preserved.

For any match in the block, let \(a,b\) be the two labels, \(C,r\)
the original orbital ratios, and \(z\) the scalar relating the two
integrals. `MeasuredBlock.ratio` computes
\[
 w_a=\frac{C}{zr}s_b,\qquad
 E^{\rm new}_a=s_b R(b),\qquad
 \frac{C}{w_a}=z\frac{r}{s_b}.
\]
Here \(E^{\rm new}_a\) is the assembled ambient distribution. The
last identity is realized as an orbital ratio for the original
ambient quotient measure. Uniqueness concerns \(w\) for fixed \(s\).
