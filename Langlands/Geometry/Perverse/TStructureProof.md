# Constructing the middle t-structure from one cut

`middleStructure` proves [the degree-zero reduction](TStructure.md) for a prime $\ell$ and a topologically noetherian scheme $X$. It assumes `HasMiddleCut ℓ X 0`, the existence of a triangle at the cut between zero and one for each object of `Db ℓ X`. The construction uses the support and orthogonality predicates of [the middle bounds](Basic.md) as the two families of `Mathlib`'s `Triangulated.TStructure`. Both predicate equalities therefore hold by reflexivity.

## Shifts and orthogonality

An isomorphism induces isomorphisms on the fibres of cohomology, and one can cancel it in the right orthogonality test. This gives closure under isomorphisms on both sides. The upper bound increases with the cutoff by monotonicity of both inequalities in its definition. The lower bound becomes stronger as the cutoff increases, since the class of test objects then increases.

`stalkShiftIso` first commutes the inclusion of the bounded constructible category with the shift. The shift sequence for ordinary cohomology and functoriality of evaluation then give

$$
 H^i(K[a])_{\bar x}\simeq H^{a+i}(K)_{\bar x}.
$$

Suppose $a+n'=n$. At a nonzero fibre the inequality $a+i\le n$ gives $i\le n'$, and the dimension bound is unchanged since $n-(a+i)=n'-i$. This proves `le_shift`.

For `ge_shift`, take $K$ in perverse degrees at least $n$ and a map $A\to K[a]$ with $A$ in perverse degrees at most $n'-1$. Shift the map by $-a$ and compose with $K[a][-a]\simeq K$. By `le_shift`, $A[-a]$ is in perverse degrees at most $n-1$. The composite vanishes by the original lower bound. Cancelling the isomorphism and using faithfulness of the shift gives the desired vanishing. Orthogonality between degrees at most zero and at least one follows directly from the definition of `ge`.

## Triangles and the heart

Topological noetherianity supplies the triangulated subcategory instance `ProEtale.isTriangulated_boundedConstructible_padicAlgClRingObj`. Write $F$ for the inclusion of `Db ℓ X` into the ambient derived category. In `liftTriangle` the first two arrows of the given triangle lift by fullness. For the last arrow, compose $F(B)\to F(A)[1]$ with the inverse of the shift comparison $F(A[1])\simeq F(A)[1]$ before lifting. Mapping the lifted triangle back cancels that comparison, which proves distinguishedness by the induced triangulation. This supplies the final axiom of `middleTStructure`.

For any integer $n$, `TStructure.exists_triangle` takes the cut at zero for $K[n]$ and shifts the triangle by $-n$. The outer terms now satisfy the bounds $\le n$ and $\ge n+1$. Mapping this triangle by $F$, including the forward shift comparison on its last arrow, gives `hasMiddleCut_of_zero` in the ambient category.

Finally, `perverseCohomology` lifts the functor

$$
 K\longmapsto {}^p\tau_{\ge 0}\bigl({}^p\tau_{\le 0}(K[n])\bigr)
$$

to `Heart ℓ X`. Here `truncGELE 0 0` applies `truncLE 0` first and `truncGE 0` second. Its two truncation bounds give membership in the heart by `mem_heart_iff`. Composing the lift with the inclusion of the heart recovers the displayed functor on objects and morphisms by definition, so `perverseCohomologyCompιIso` is the identity natural isomorphism.
