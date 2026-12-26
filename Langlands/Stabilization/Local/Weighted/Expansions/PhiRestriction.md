# Restriction of the weighted character map

`PhiRestrictionStatement` gives the analytic implication of the lemma in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6, printed pp. 335–338. It uses the maps of `WeightedPadic.Phi`
characterized by the equality of the ordinary trace coefficients on their
output with the weighted character coefficients on their input.

`PhiCoordinates` records the ambient height chart, the Levi orbital chart
with its height lattice, the height projection, the weighted spectrum
and the probability Haar measure on the imaginary torus. The existence
and uniqueness of a representing map in each chart are hypotheses. The
source lattice is assumed full and the source traces satisfy
`WeightedSpectrum.TraceSeparates`, including continuity in the twist.

`PhiRestriction` supplies compatible restriction maps for the compact and
almost compact spaces. The component identities are indexed by the
embedding of the source Levi heights into the model heights. In the group
application one needs the restrictions from `AlmostRestriction`, together
with compatibility of the ambient height projection in the chosen lattice
coordinates.

For each source index $i$, `twists` selects the model indices corresponding
to the twists by $\kappa\circ q$ in III.2.6. The spectral input on compact
tests is the pointwise inversion data of `TwistIntegral` both for weighted
characters and for ordinary Levi traces. `Matches` equates the phased
integrands in the source and quotient coordinates, allowing a change of
lift. The quotient and model measures are identified with those in the
respective spectra. The Haar coordinates for group measures are fixed as
on printed p. 336.

The first two conclusions are the coefficient identities (1) and (2)
for almost compact tests and classes. Each uses the sum with factor
$\operatorname{vol}(D(F)_c)^{-1}\kappa(d)^{-1}$, with the same compact
character and measure data on both sides of the diagram. The last two
conclusions give
$$
 \phi_{\tilde M}(\operatorname{res} f)
   =\operatorname{res}_{\tilde M}(\phi_{M^H} f)
$$
for all almost compact tests and in particular on compact inputs. The
pointwise inversion hypotheses include the input about intertwining
operators in the application. Their verification for specific spectra is
separate from this implication.
