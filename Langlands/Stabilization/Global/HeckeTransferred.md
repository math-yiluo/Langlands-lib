# Twisted stabilization from the nonzero transferred pairs

`HeckeTransferredStatement` is a conditional derivation of the twisted identity in Arthur, *The Endoscopic Classification of Representations*, §3.2 (3.2.3) and Hypothesis 3.2.1, pp. 134–137, and Mok, arXiv:1206.0882v5, §4.2 (4.2.1) and Hypothesis 4.2.1, pp. 88–90. It takes the identity on pairs `B.SpectralIdentity d` in the form of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241. The comparison uses the traces of X.5.1, pp. 1204–1206, and X.5.8–9, and the fixed-radius and spherical decompositions of Arthur §§3.1 and 3.3, (3.1.1) and (3.3.2)–(3.3.3), pp. 122–126 and 138–140.

## Constructing the displays

Fix a spectrum $S$ with coefficients $d$ and an exhaustive family $B$ as in `HeckeDiagram.Twisted`. For each finite $V$ containing the base $X.V$, `HeckeTransferred.display` takes precisely the pairs
$$
 \{(\nu,c)\mid S.\mathrm{part}(d,V,\nu,c)\ne 0\}.
$$
This tests the whole coefficient vector. `Alignment` requires that $X.V$ contain the ramification set, that every transfer row use $X.U$ as its target Hecke spectrum, and that each constituent with nonzero coefficient have a continuous central character trivial on rational central points.

* `realized` proves that each such $c$ is realized by an ambient Satake family. Otherwise every indicator for transfer to $(\nu,c)$ would be zero, by the target component of `SphericalTransfer`. Thus every transferred part vanishes, contradicting the spectral identity. This uses no separation of the terms of a sum.
* `compatible` takes a nonzero entry of the coefficient vector. Its representation has a nonzero fixed vector for the outside compact. An inserted local central element has a singleton double coset transversal. Applying the spherical equation to the fixed vector identifies the one-place value with the central scalar by cancellation of that vector. This gives the compatibility at **every** place outside $V$. The restriction to the Hecke central subgroup is automatic since that subgroup is trivial.

## Hypotheses of the comparison

The general implications `HeckeHypothesisStatement`, `HeckeRealizationStatement` and their two sets of named laws are assumed. The chart `X.TestChart T K` identifies the twists, infinite compacts and outside levels, requires the trivial Hecke central subgroup, and specifies the action on the infinite compact and the finite factor. Inversion on the canonical split centre is separate. Assume `M.Realizes K S N d` for the discrete model and the absolute main and individual proper trace bounds of [HeckeRealization](HeckeRealization.md) on the displays just constructed at all $V\supseteq X.V$.

The other inputs are the ordinary diagram with its inputs, the three alternatives for the dual centre and the coefficient data in `P`, admissibility of the Hecke system, the orbital charts with Whittaker normalization, the Artin product, `B.Inputs N` and `PreservesSize B N`. These have the same meaning as in [HeckeHypothesis](HeckeHypothesis.md). Establishing the spectral identity and constructing these model, analytic and transfer inputs are outside this implication.

## What the identity gives

The height space is trivial. The coefficients and the distribution equal the transferred ones, the model satisfies `B.TraceIdentity`, the tests transfer and the weights agree. The conclusion supplies the radius linear forms $I_t$, level expansions $R_t$ and test equivalence $e$ together. The values are the shell sums on $e(f)$ for all real $t$. `Evaluation` identifies the sum over nonnegative radii and the comparison at every level where the test has the outside unit. `AtLevels` compares the selected traces cofinally. At each nonnegative radius `P.Identity` includes simultaneous matching on the whole Hecke space, the weighted sum for every matching family and the vanishing outside the finite set of relevant data at the level. `P.system.Stabilizes` includes stable reduction on the endoscopic sides.

`regroup_display` replaces the display at a single level, constructs the expansion with that choice, and applies uniqueness at the common level. `all_displays` thereby identifies $R_t(V,f)$ with the sum of the displayed partial traces over each fibre of the Satake family map for **any** display. For a display satisfying the component estimates it also recovers `AtRadius` on its full set of labels. This distinction matters when main and proper traces cancel. Vanishing of the combined contribution does not assert separate vanishing.
