# Global support and exhaustion from the character comparison

`HeckeGlobalSupportStatement` combines the induction in `HeckePreliminary`
with the character comparison in `HeckeProductBlocks` and the consequences
for the discrete spectrum in `HeckeExhaustion`. The sources are Arthur,
*The Endoscopic Classification of Representations*, §§3.4–3.5,
pp. 145–163, Proposition 3.4.1, Corollaries 3.4.2–3.4.3 and Proposition
3.5.1, and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 95–98,
Proposition 4.3.4, Lemma 4.3.6 and Corollaries 4.3.7–4.3.8. The data
and their embeddings are indexed together, so the family can retain
both unitary embeddings in (4.3.25).

## Inputs to the character argument

Fix a simple family \(J\) over one ambient linear parameter space. An
excluded label is a pair \((t,c)\), with \(t\geq 0\), outside the
simultaneous image of the radius and Hecke class of a parameter. The
trace formula inputs are counted resolutions of the discrete spectra
of the simple data, in the sense of `HeckeFamilyCount`, and spectral
bounds at the excluded labels. `LocalModels` requires one collection
of irreducible models at each such label for which every index admits
a regular localization as in `HeckeProductBlocks`. This includes the
transfer, local character and bounded section hypotheses there.

The coefficients in this application are the positive endoscopic
weights times the isotypic multiplicities. The characters are those
of the actual copies in the canonical discrete spectrum. In particular
`HeckeDiscrete.Realizes` identifies their traces independently of the
choice of Hilbert model. The first conclusion is `J.CharacterInputs`,
including isolation for every choice of models at each excluded label.

## The induction step

`Preliminary` retains the ambient stabilization and parameter
specialization, the classification of the linear Hecke classes, the
product and proper Levi inputs and the ordinary spectral comparison.
`R.Below N` is the induction hypothesis on the indicated smaller
degrees. No final local classification in degree \(N\) occurs as a
premise.

For each excluded label `Exclusion` records the comparison before
positivity, including the vanishing sum of weighted compression traces
on compatible families, then emptiness of each selected discrete fibre
and vanishing of its compression trace on all tests. For every simple
coordinate the conclusions include support on the parameter image for
the invariant and stable components on symmetric tests, exhaustion of
the discrete parts, and the orthogonal Hilbert sum over the parameters
with convergence of projections. At each nonnegative radius the
invariant and stable parameter sums give the corresponding forms of the
ordinary system on symmetric tests. Their summands have uniformly finite
support at every Hecke bound.
