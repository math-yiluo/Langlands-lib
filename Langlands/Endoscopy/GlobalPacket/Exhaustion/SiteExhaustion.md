# Exhaustion by arithmetic range on one spectral expansion

`SiteExhaustionStatement` is a conditional reduction of the exhaustion
and multiplicity argument of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8). It joins
`SiteIdentities`, `RemainingSites` and `GroupedTrace`, keeping the same
Hecke labels and the same expansion throughout.

## Spectral comparison

Assume the late Siegel, unitary pair and supplementary row comparison
statements. With twisted comparison data, spectral induction and separation,
the assertion gives `U.Conclusion`. For each comparison, parameter and
automorphic model with `HeckeSpectralLabels.Data`, it supplies an expansion
satisfying `AtParameters`, the single family identity and the result of
`HeckeParameterSlice`. Compactness of the adelic quotient of the parameter
field is an explicit instance.

Fix simple sites, ranks and spectra satisfying support below the standard
degree, frames, local models off the parameter image, and principal places.
Then `SiteExhaustion` gives decomposition, agreement of the inside spaces
in the two displays and existence of principal matches at all simple sites.

## Inputs at the sites

For arbitrary such matches, targets, sources and local packet families,
assume the following.

* There are dual block charts at cofinitely many good places, and the
  opposite block condition holds.
* `SiteComparisons` supplies full-degree fixed blocks in the appropriate
  embeddings and, where there are omissions, companion or retained
  comparison data as specified in `SiteIdentities`.
* At every parameter there is a family model with regular localizations
  covering the indices above absent sites. This condition concerns labels
  in the parameter image and is separate from the off-image condition.
* `SelectedLabels` holds on all required Levi levels. `ProjectedProducts`
  holds for the proper products at absent sites.
* `GroupedInputs` supplies the presentations, level coverage, local
  involutions and compactness, stable matching on admissible parameters,
  lifted matching on proper parameters and the component group exponent
  condition and active weights on absent parameters. In particular the
  occurrence index type is empty at absent sites by hypothesis.

## Simultaneous conclusion

Every singleton is admissible somewhere. At each absent site the actual
selected fibre is empty and its trace form vanishes. Each site has stable
support. There is one choice of actions giving both `CountedConclusion`
at each site and `ParameterTrace` for the family. This includes the counts
on admissible parameters, matching, assembly on the original display, and
zero inside space for every nonadmissible parameter. The corrected trace
is simultaneous in the parameters at all sufficiently large levels for
each matching test and family.

The implication does not construct the spectral, arithmetic or local data
for a particular group. Its equivalences and counts concern the prescribed
Hecke actions, including the symmetric tests and orbit conventions in
`CountedFamily`.
