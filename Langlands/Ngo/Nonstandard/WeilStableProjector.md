# Frobenius and the stable projector

For the stable parts in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§6.2.1 and 8.8.2, a finite geometric quotient may have nontrivial Frobenius action. This module constructs an arithmetic realization of the invariant summands given a geometric action normalized by Frobenius. The base is a separated scheme of finite type over a finite field and the coefficient prime is invertible there.

Fix a perverse sheaf $A$ on this base. Write $B$ for the Weil realization of its underlying arithmetic complex, $U$ for the forgetful functor on Weil complexes, and $F$ for Frobenius pullback on the geometric derived category of adic sheaves. Via [the comparison of geometric pullback with Weil realization](../../Geometry/Perverse/ArithmeticVanishingProof.md) and the equivalence of the adic and condensed models, `onWeilCarrier` transports the action maps to endomorphisms $m_g$ of $UB$. For $\theta:F(UB)\to UB$ the derived Weil structure, `FrobeniusNormalizes` requires a permutation $\tau$ of the indexing group satisfying
$$
\theta\mathbin{;}m_g=F(m_{\tau g})\mathbin{;}\theta
$$
where composition is written in diagrammatic order. The underlying predicate `FrobeniusPermutes` works with any indexed family.

For a finite family, sum the equations and reindex by $\tau$. The resulting equivariant sum lifts to an endomorphism of $B$ by `IsoAlgebra.exists_forget_mapDerivedCategory_map_eq` in WeilConjectures. This uses the derived lifting theorem, so the maps need only satisfy the displayed equations in the derived category. Fullness of [Weil realization](../../Correspondence/Laumon/WeilRealizationFullyFaithfulProof.md) gives an arithmetic endomorphism. By naturality of the comparison and faithfulness of the inclusion of bounded constructible complexes, its geometric pullback is the sum of the original action maps. This proves `FrobeniusNormalizes.normDescends`.

For a finite abelian group, apply [division of the norm and splitting](StableNorm.md) in each degree to deduce `stableGrading_of_frobenius`. Both the geometric actions and the displayed compatibility with Frobenius are inputs. The permutations can vary by degree.
