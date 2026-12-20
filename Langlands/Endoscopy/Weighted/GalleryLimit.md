# A weighted limit from rank one formulas

`GalleryLimitStatement` gives a sufficient condition for the local limit
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196. The criterion combines the corrected
extremal vectors and successive ratios in Arthur, *The local behaviour of
weighted orbital integrals*, §3, pp. 236–239 and §4, pp. 240–244, with
the polynomial integral method of §6, pp. 252–254. The module states the
implication without proof.

Take an `OrbitChart` $C$ of degree bound $D$ over a nonarchimedean local
field of characteristic zero. Its compact coordinate set $K$ must have
positive measure. Assume `SeparatesConstants` for the general position
set and the root and Levi conditions of `ExtremalLimitStatement`. The
hypothesis `Realizes` identifies the raw vectors with the indicated
representations and chamber heights on the test support. The two other
geometric requirements on the same vectors are as follows.

* Each vector is a `TriangularOutput` of degree at most $D$ within the
  general position set. `TriangularOutputStatement` then gives the common
  component denominator in `Denominators` for that vector.
* A map from a reference parabolic marginal to the chart coordinates
  preserves the measure, including the compact volume in that marginal.
  `Galleries` requires measurable raw norms and one gallery per vector.
  Each step satisfies `HeightGallery.step` with its rank one polynomial
  formula. Its ambient orbital measure and point agree with those of the
  reference motion. The last height in reference coordinates gives the
  raw norm on $K$ in the almost everywhere sense of `terminal`.

If $r_i$ and $d_i$ are the character index and exponent of step $i$,
`Galleries` requires $\sum_{i:r_i=j} d_i=\operatorname{order}(ω,j)$.
Regrouping by $j$ therefore identifies the corrected norm in
`GalleryMassStatement` with $\|\operatorname{factor}(ω,b)\,w_ω(b,x)\|$.
The product is one for an empty gallery. This gives `Mass`, and
`OrbitMassStatement` gives `Bounds` since separation implies density of
general position. Applying `ExtremalLimitStatement` yields eventual
integrability of every intermediate weight and convergence of the signed
sum `A.deformation`. Its limit is the value at one of a finite linear
combination of compact polynomial integral terms agreeing with that sum
in general position near one (`CompactValue`).

The parabolic comparison enters through the specified map of measures
and the raw norms. The criterion does not construct the galleries or
identify an arbitrary orbital integral with such a chart.
