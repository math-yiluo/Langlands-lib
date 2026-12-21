# Arithmetic perverse comparison from globalizations

This is a conditional form of the final step in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–8, and the cohomological argument in Halleck-Dubé, Corollary 17.14. The first base $X$ models the common anisotropic or elliptic open. All comparisons are in the arithmetic category.

## The elliptic comparison

For two bounded complexes $C,F$ on a separated finite type base over a finite field, `gradedComparison_of_globalizations` gives a common semisimplification of their perverse cohomology objects in each degree. It uses three inputs.

* `GlobalizationsAt` at every finite point gives stable fiber presentations and products after each positive residue field extension. Each paired local factor has its own auxiliary globalizations with good open support and transverse data, as specified in `Globalization`.
* `PurePerverseFactors` for each complex requires weight $w+i$ for all simple constituents in perverse degree $i$, with the same embedding and $w$ on both sides.
* `SimpleTraceIndependent` requires linear independence over $\mathbb Z$ of the arithmetic trace functions on the simple perverse isomorphism classes. The tests include every positive extension degree and every rational point over that extension.

The first input gives equality at all tests by `arithmeticTrace_eq_of_globalizations`. The last two recover equal multiplicities separately in every degree by `common_pure_of_trace_eq`. In particular the independence here concerns the whole heart. A result for irreducible lisse sheaves on a smooth open alone would leave the other supports untreated.

## Extension from the elliptic locus

For an open immersion $j:X\hookrightarrow Y$, `fineComparison_of_globalizations` requires arithmetic identifications of each of the two restricted graded families with the respective perverse grading on $X$. It also requires supported lifts on a support cover for both original families. Transport the common semisimplification across the two isomorphisms, then apply `gradedComparison_iff_of_cover`. The support input excludes boundary subquotients. This is where the argument of Corollary 17.14 uses Corollary 14.9. Exactness of intermediate extension on arbitrary perverse sheaves is never assumed.

`fineTrace_eq_of_globalizations` takes identifications at the level of restricted complexes instead. Open restriction preserves the heart and commutes with perverse cohomology, providing the preceding identifications. Additivity then gives equality of arithmetic traces at every test on $Y$, including at boundary points. The geometric realization of the fine summands, support, and the numerical factors in the weighted formula remain separate issues.
