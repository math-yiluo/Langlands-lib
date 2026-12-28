# Simple sites of the restricted comparison

`CriticalSitesStatement` collects the analytic and coefficient inputs that
use a common choice of simple sites. It is an internal specialization of
`HeckeAdaptedFrame`, `HeckePartition`, `SimpleGlobal` and
`CriticalCoefficients` to the Hecke diagram of `HeckeFromMWParameters`.
The family is exactly
`J = Z.family Φ U.ordinary Y.W'`, with `U` the comparison data and
`Y` a spectral expansion for the same twisted system, norms and weights.
The result does not assert that such an expansion exists.

Assume `HeckeIdentityTestStatement`, spectra `Q` for the selected sites
`Z`, and trivial auxiliary central subgroups off those sites. On each
simple site assume maximality of the compact subgroup at infinity and
`CanonicalHalfMass` for the trace frame selected using that maximality.
Then the system is admissible, has symmetric transfer for `J.σ` and has
trivial auxiliary central subgroups everywhere. One choice of resolutions
works for all radii and classes. It gives `SpectralBounds` on each fibre.
The ordinary parts also satisfy `Covers` for the transfer on each simple
site, so that the level parts are disjoint and account for the parts with
nonzero outside fixed vectors there.

There are two further conclusions with their own sitewise hypotheses.

* Given a block realization with identity source symmetries, its infinite
  model and its finite models at all finite places, the image of the
  simple coordinate lies in the range of transfer (`Lifts`). Projection
  from compatible families onto the full test space of that coordinate
  is surjective.
* Given global coefficient data `Ac` for the datum at the site with
  `SimpleTwist Ac`, the diagram weight is the complex image of
  `arthurCoefficient Ac`. If the outer group is a subsingleton this is
  $1/2$.

The source for the family projection is Arthur, *The Endoscopic
Classification of Representations* (2013), §3.4, (3.4.11), pp. 150–151
and Corollary 3.5.3, p. 163. See also Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§4.3, pp. 95 and 99–100. For the coefficient see Arthur, §3.2,
(3.2.2), (3.2.4) and (3.2.6), pp. 133–137, and for its unitary use
see Mok, §6.2, pp. 160–163. The frame, coverage and local model
hypotheses express the conditions used by the Lean specialization.
