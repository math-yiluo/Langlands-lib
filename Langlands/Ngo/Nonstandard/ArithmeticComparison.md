# Comparing arithmetic semisimplifications over the good open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6, compares graded perverse sheaves after arithmetic semisimplification. For two families $K,L$ in the perverse heart on $X$, `GradedComparison` requires a [common semisimplification](SplitExtension.md) for each pair $K_i,L_i$. In the application the heart is over a finite field $k$, so the relation retains arithmetic descent data. Every isomorphism invariant additive on short exact sequences agrees degree by degree by `GradedComparison.invariant`.

Let $X$ be of finite type over $k$ with $\ell$ invertible, and let $j:U\hookrightarrow X$ be an open immersion preserving the heart under pullback. Assume a [support cover](SupportRestriction.md) and supported lifts for each of the original objects $K_i,L_i$. The ambient schemes may be over a different finite field or its algebraic closure with $\ell$ invertible. The [finite length theorem](../../Geometry/Perverse/FiniteLengthProof.md) gives length induction on each ambient scheme. Then `gradedComparison_iff_of_cover` proves that the comparison on $X$ is equivalent to the comparison on $U$.

Indeed `SupportCover.noBoundarySubquotients` excludes nonzero boundary subquotients of the two inputs. The equivalence follows from `commonSemisimplification_iff` applied to open intermediate extension in each degree. In the lifting direction the argument extends the single common semisimplification constructed on $U$. No identification of semisimplifications under pullback to the covering spaces is needed.

## Transverse criterion

Suppose in addition that $U$ is smooth, connected and of finite type over $k$. Let $A,B$ be graded lisse sheaves satisfying [the scheme torsor criterion](Transverse.md) at every finite point. Suppose that semisimplifications $S_i,T_i$ of the two restrictions are [transverse models](PerverseComparison.md) for $A,B$, using the same geometric point and the same dimension parameter $d$. This hypothesis identifies perverse degree $i$ with the shifted arithmetic lisse semisimplification in ordinary degree $i-d$.

`gradedComparison_of_transverse` constructs the comparison on $X$. The transverse theorem gives $S_i\simeq T_i$, so $T_i$ itself works as a common semisimplification on $U$. Apply the equivalence above.

## Computing the models from lisse sheaves

Let $U$ be irreducible, affine, smooth and separated of relative dimension $d$ over $k$. `gradedComparison_of_shifted` assumes isomorphisms $j^*K_i\simeq A_{i-d}[d]$ and $j^*L_i\simeq B_{i-d}[d]$ and the scheme torsor criterion. Choose a geometric point by [lifting](../../AbelianScheme/AlgClosedIsogenyPointLifting.md) the geometric point of the ground field along the surjective structure map. The transverse calculation gives a single graded model for both families. By [exactness of the shift and the filtration by lisse factors](../Counting/LisseShift.md) it gives genuine semisimplifications of the two restrictions. Apply the support criterion above.

If both restrictions have lisse cohomology in every perverse degree, `gradedLisse` assigns to $K$ in ordinary degree $n$ the local system associated to $H^{-d}(j^*K_{n+d})$. `gradedComparison_of_lisse` applies the torsor criterion to these two canonical families. Recovering each perverse sheaf from its ordinary cohomology gives the required isomorphisms.

## Bounded constructible complexes

`perverseGrading` takes the middle cohomology objects of a bounded constructible complex on $X$. For two such complexes $C,F$, `gradedComparison_of_complex` assumes supported lifts for these perverse gradings, lisse cohomology of both restricted complexes and the scheme torsor criterion for their ordinary cohomology sheaves. Restriction to the open preserves the heart by preservation of both middle bounds. By [open restriction and the computation of middle cohomology on the lisse locus](../Counting/LisseTruncation.md), the restricted perverse cohomology object in degree $i$ is the ordinary sheaf in degree $i-d$ shifted by $d$. The shifted criterion therefore compares the two perverse gradings.

For a separated good open $X$ of finite type over a finite field, `GradedComparison.arithmeticTrace_eq` applies [additivity along the perverse truncation tower](PerverseTrace.md) to the comparison. The trace functions of the two original complexes agree at every point over every finite extension of the ground field, including points of $X$ outside $U$.

Identifying the torsor stalks for the Hitchin fibration, verifying support as in §7.8.3 and extending the comparison to the whole anisotropic locus in §8.8.8 remain separate problems.
