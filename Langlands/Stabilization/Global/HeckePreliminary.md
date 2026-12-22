# The preliminary comparison at a fixed standard degree

`HeckePreliminaryStatement` states a conditional induction step for Arthur, *The Endoscopic Classification of Representations*, Proposition 3.4.1 and Corollary 3.4.3, pp. 145–152, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.4 and Corollary 4.3.8, pp. 95–98. It also records the weighted identity (3.4.13), corresponding to (4.3.25) in the unitary case. An index in the family includes its embedding, so the comparisons for the two unitary embeddings can occur in the same sum.

## Hypotheses

The ambient stage has standard degree \(N\). The simultaneous parameter image consists of the pairs \((t(\psi),c(\psi))\) for the linear parameters of that degree. `R.Below N` assumes both support of the invariant and stable components on symmetric tests and exhaustion of the discrete isotypic parts, **only in smaller degrees** in the indicated family of groups. `PreliminaryLemmas` collects the general Hecke, spectral and character implications used in the step.

For a simple family `J`, `J.Preliminary R` contains the following data.

* The stabilization, expansions and specialization at all nonnegative radii are the inputs and outputs of `HeckeCorollaryStatement` on the ambient group. The family uses the same transfers and stable classes, with existence of symmetric transfer representatives.
* The linear classification, separation by the standard representation, normalized ambient trace formula and identifications of the joint labels enter through `Classifies`, `Separates`, `AtRadius` and `GLLabels`.
* A nonzero stable component on a nonsimple datum on a symmetric test has a `ProductSource` in the lower ranks. At every simple datum the ordinary `ProperSystem` and `SpectralSystem` supply the stabilization with the trivial term removed and the normalized spectral comparison. These include the corresponding product and proper Levi factorization hypotheses. The lower-rank labels and their block formulas are specified in `HeckeInduction`.

Thus stabilization and the proper factorizations are required here. The linear classification comes from the general linear classification in Arthur §1.3 and its analogue for the linear group over the quadratic extension. No local packet parametrization or prior exhaustion at degree \(N\) occurs in these hypotheses.

## The two conclusions

For each \(t\ge 0\) the first conclusion is the identity on **all** compatible families. Fix a class \(c\) such that \((t,c)\) lies outside the parameter image. The ambient component vanishes by the linear classification. The proper product terms vanish by the smaller-degree support and the block formulas. On each simple group the reduction identifies the invariant component with the discrete compression trace and, on symmetric tests, with the stable component. `OffImage.weighted` identifies every weighted stable term with `traced`, which is extended by zero away from the simple data. Consequently `OffImage.vanishing` gives the unconditional sum

\[
 \sum_{e\ \mathrm{simple}}\widetilde\iota(N,e)\,
   \operatorname{tr} R^{G_e}_{\mathrm{disc},t,c}(Y_e)=0
\]

for every compatible family \(Y\). The sum is supported on the finite set of its nonzero representatives. This conclusion does not use isolation of character terms.

The second conclusion uses `J.CharacterInputs` outside the image. It requires finite multiplicities, finiteness of contributing characters on each Hecke bound and the leading rows for the expansion by the actual irreducible copies. These are the analytic and local character inputs to the argument of Arthur §3.5 and Mok Lemma 4.3.6. `HeckeWeightsStatement` then excludes every isotypic part at that pair of labels. This gives `Exhaustive` and makes the discrete trace vanish. The two equalities of the simple-group reduction give `Supported` on symmetric tests, including locally outer-invariant tests in the even case. The local construction of the leading rows is a separate problem.
