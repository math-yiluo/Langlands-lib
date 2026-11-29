# Chart sections on localized analytic spaces

For a full quasi-isomorphism of domain-closed atlases, the
section pullback is bijective. The reverse strong map is defined
on a locally refining target subatlas. Its composite with the
original map is the target subatlas inclusion. The composite
of the lifted forward map with the reverse is the source
subatlas inclusion. Pullback along each subatlas inclusion is
the refinement equivalence. The two composites give bijectivity
of the original pullback on the full section algebras.

`localizedChartSectionFunctor` uses this fact to descend the
contravariant section functor to the analytic localization of
saturated atlases. It recovers the original bounded section
pullback along every compatible strong representative.

The localization is based on V. G. Berkovich,
*Étale cohomology for non-Archimedean analytic spaces* (1993),
Definition 1.2.9 and Proposition 1.2.10, printed p. 19 (PDF p. 16).
The original chart section algebras are the compatible families
for the affinoid atlas restrictions of Definition 1.2.3,
printed p. 16 (PDF p. 13).
