# Ordinary spectral systems for the simple terms

The reduction in Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 149–150, (3.4.8)–(3.4.9), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 95–96, (4.3.19)–(4.3.21), has two parts. Proper endoscopic products contribute through lower stable distributions. Proper Levi terms in the invariant trace involve discrete selections on inducing spaces. `HeckeSimpleSystemsStatement` combines these reductions for the groups in a single twisted expansion.

## The inducing labels

`HeckeLower.Selected` exhibits an isotypic part at a specific admissible level of the smaller group. Its pair has the designated radius and image of its spherical class. Unfolding the union defining the global selection gives `discrete_iff_selected`.

`HeckeLevi.Inducing` is a hypothesis on the actual pairs in the display. For every regular class and each selected part in its inducing representation, the standard labels must have the block description
\[
 s\oplus s^\vee\oplus r,\qquad 2\deg s+\deg r=n,\quad \deg s>0.
\]
Here the last block is absent or comes from a residual group of smaller standard degree. In the latter case the input specifies the residual degree, a selection there, and the label identities for every possible transported residual parameter. It does not require such a parameter to exist. The identities in `Reads` use the radius of the sum of the archimedean weight multisets and the product of the unramified polynomials almost everywhere. `sources` passes from a selected part to the corresponding `LeviSource` at the image class of its pair.

## The simple family and the reduction

For each ordinary link the restriction on the target uses the designated auxiliary component, extended by zero on all other summands. The component tests in `D.Inputs.realizes` obey that restriction throughout the construction.

`SimpleSites.Spectra` supplies an ordinary model and component dictionary at each simple site, the inducing block rules, symmetric transfer and the tensor product decompositions of `HeckeSimpleForms`. The latter apply both to nonsimple indices of the twisted system and to proper children of simple indices. `Spectra.family` keeps the data, coefficients, classes and transfers of `SimpleSites.family` and uses the enlarged displays of `HeckeSimpleSpectrum`. The system `proper` thus has the original invariant and residual forms. The system `spectral` uses the ordinary model itself. Its trace at each radius follows from realization, and its partition and trace class come from the ordinary model lemmas.

Suppose that support and exhaustion hold in strictly smaller degrees (`R.Below n`) and the parameter comparison separates the required labels. Fix \(t\ge0\) and a class \(c\) for which no single parameter has both labels. A nonzero nonsimple contribution on a symmetric test would give two nonzero lower stable factors. `no_product` applies the lower-degree argument to exclude them. At each simple index `reduce` applies the ordinary reduction to `proper` and `spectral`. The proper children vanish on symmetric tests and all the relevant proper Levi selections are empty. The invariant component is the ordinary discrete trace on all tests and agrees with the stable component on symmetric tests.

Finally `original` transports the trace predicate to the original discrete display by equality of the selected parts, then recovers that display's level sums from its own partition. Both displays therefore give `Reduced`. The assertion does not yet give vanishing of the simple discrete traces. That requires the ambient comparison and a character argument.
