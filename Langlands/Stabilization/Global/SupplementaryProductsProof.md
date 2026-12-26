# From simultaneous orbit selection to supplementary vanishing

`supplementaryProducts` proves `SupplementaryProductsStatement`. It applies the argument on p. 164 of Arthur, *The endoscopic classification of representations*, to the finite products of pp. 161–162, (3.5.9)–(3.5.11). The distinction between the two sides of (3.5.12) is important. On the character side only the entry aggregated over each local orbit is needed. On the supplementary side the proof controls the individual traces.

## A finite set through a given index

Work with an index $l$ active in a chosen localization. At each place take the finite set of orbits containing the leading orbit of $l$ and closed towards the leading orbit of any row contributing a nonzero term there. Form their finite Cartesian product $O$. Adjoin $l$ to the union, over $o\in O$, of the supports of the weighted entries at $o$. The supports are finite by `ProductRows`.

Every member of the resulting set $I$ is active and its leading tuple belongs to $O$. For an index in one of the supports, a nonzero product requires a nonzero entry at each place. A nonzero finite sum contains a nonzero term. Its orbit and coefficient give precisely the local closure condition. Consequently all weighted terms outside $I$ vanish at each leading tuple of $I$. Including $l$ separately works even when its own coefficient is zero.

## The supplementary terms

If the distinguished datum is active, collect one occurrence for each nontrivial supplementary term in the given finite list at $q$. The trace identification provides these occurrences. Put the empty list at every other place. A selected leading orbit has trivial $R$-element by the first-term and identity properties of the model. The orbit equivalence identifies this orbit with the selected local leading orbit. Each collected occurrence has nontrivial image, so its indicator value there is zero. The scalar relating the two trace normalizations preserves this equality. The factorization at $q$ from `Assembles` retains exactly the prescribed local restriction and supplies the complementary test.

If the distinguished datum is inactive the member is zero. Use zero for both factors. The integrated operator at zero vanishes by its integral formula, so its composition with the lift has zero trace.

## The block and the coefficients

Transport the Hecke bound along the equivalence between the two family spaces. The positive expansion result gives pointwise finite support and the product row result gives the required finite supports and assembly. Apply `SupplementarySectionsStatement` at each leading tuple of $I$, with the active indices in $I$ and the extra occurrences just described. The weighted equality holds everywhere, so the test kills the terms outside $I$. On $I$ the unweighted entries are exactly the products of model entries by the orbit identifications. Reindex the models by $I$, retaining repeated localizations, and set the additional multiplicity to one. The supplementary conclusion of `OrbitProductsStatement` now supplies an isolating block. Doing this for every $l$ proves `Isolates`.

Finally use the prescribed standard character realization at $q$ for the finite list of triple labels. `StandardTraceInterpolationStatement` interpolates each singleton indicator on that list. With the projection and presentation hypotheses, `SupplementaryTracesStatement` gives the embedding, the supplementary vanishing predicate and the individual coefficient conclusion.
