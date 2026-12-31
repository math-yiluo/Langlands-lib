# Uniform compact bounds for real K-space transfer

`CompactTransfer.Real.KSpaceCompactTransferStatement` gives a conditional form of the real K-space corollary of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.5, p. 464. It applies the spectral method of IV.3.3–4, pp. 460–463, to the maps determined by orbital matching. The final conclusion also uses the descent hypotheses for the simultaneous image theorem of I.4.11, pp. 95–96.

## Input on the components and data

Take the real K-space `K`, component analytic data `C` and diagram `Z : KDiagram C`. Its top indices $d$ are the finite family of data under consideration. Each has a real auxiliary extension with affine structure morphism upstairs. Supply norm rows with rational representatives and factors for each component and datum. `RegularMatching` requires raw matching on every component, agreement of the discriminant roots, continuity of the stable orbital functions and density of the common regular set.

Choose maximal compact subgroups on each source component and on each auxiliary group upstairs. These choices govern left and right compact types. They are separate from the indexing of inner forms by the K-space. Source tests are smooth with compact support. Auxiliary tests are smooth, transform by the inverse central character of the stable data and have support over a compact set downstairs.

Assume the following spectral data.

* The source types are orbits of a finite group $G$ acting on $U$. For each $d$ an equivariant bijection for an inclusion $H_d\to G$ gives the orbit map $j_d$ from the auxiliary types.
* A `TraceModel` on each source component supplies a finite Levi family with central character blocks, a Weyl action preserving types by finite trace expansions, and a transform with image the invariant families. It includes interpolation on discrete inducing blocks and a locally finite support comparison with the trace coordinates. A `StableModel` on each target includes an ordinary trace model upstairs and an injective stable transform with the vanishing property `projection` at each auxiliary type.
* For each scalar coordinate $y$ of the stable transform at $d$, assume `MatchedTrace` at the image under $j_d$ of its type. On matching tests in each component, the coordinate must be given by a fixed finite linear combination of trace evaluations at eigendistributions of that type. The zero combination is allowed.

These are hypotheses on the geometric and representation theoretic inputs. The statement does not construct those inputs for a given triplet.

## Conclusions

A unique family of continuous linear maps from the invariant quotient to the individual stable quotients satisfies the common normalized orbital rows. Write $T_d$ for the resulting maps on raw source tests in fixed measures. For every finite set $s$ of source types and test $f$, one test $f'$ realizes the cut to $s$ in each source transform. Simultaneously, its transfers have the stable coordinates of $T_df$ at types mapping into $s$ and zero at the remaining types.

`Control` gives compact-finite representatives for each transfer of a compact-finite test. Given a finite source type bound there is a bound for each target valid on all such tests. Conversely, given bounds for all targets, one finite source bound works for every tuple **already in the joint image** admitting representatives with the indicated target bounds. The replacement test preserves every transfer.

For the measured conclusion, assume the elliptic descent and row hypotheses `A.Descent` and `A.Rows`, comparison with the extended map on Levi pairs, coverage, a source grading, the target leading term condition, and detection and lifting on proper layers as in `KDiagram.image_of_descent`. Then `MeasuredImage` gives injectivity, the unique extension criterion for the image, and the cuspidal image. `BoundedImage` adds the forward compact bound and one uniform inverse bound for the full and cuspidal criteria in Haar coordinates. Uniqueness in the inverse criteria is uniqueness of measured invariant classes.
