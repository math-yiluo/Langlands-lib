# Lie dimension of the derived group from the ambient root datum

`Langlands.GroupScheme.derivedLieDimensionCoroot` proves
[`DerivedLieDimensionCorootStatement`](DerivedCorootDimensionStatement.md).
For a connected reductive group $G$ over a field $k$, let $D$ be its derived
subgroup and $T$ a maximal torus. Write $P$ for the given reduced root datum
of $(G,T)$ over an algebraic closure, with finite root index type $J$. Then

$$
\dim_k \operatorname{Lie}(D)
 = |J| + \operatorname{rank}_{\mathbb Z}\langle P^\vee_j \mid j\in J\rangle.
$$

Here $P^\vee_j$ denotes `P.coroot j`. The proof combines the split Lie
dimension formula with the integral comparison of root data for the derived
inclusion.

## Passage to the algebraic closure

`IsDerivedSubgroup.isConnectedReductive` gives smoothness, connectedness and
affineness of $D$. Consequently `SubgroupProductOrbit.lie_dimension_baseChange`
preserves its Lie dimension under extension to $K=\overline{k}$.
`derivedSubgroup_baseChange_eq_of_field` and `IsDerivedSubgroup.baseChange_of_eq`
identify the base-changed inclusion with a derived subgroup of $G_K$.
By `maximalTorusBaseChange`, the prescribed $T_K$ is still maximal. We can
therefore use the supplied datum directly over $K$.

## The geometric calculation

Suppress the base change from the notation. By `derivedSubgroupSemisimple`,
$D$ is semisimple. `IsDerivedSubgroup.exists_compatible_maximalTorus_of_isAlgClosed`
gives a split maximal torus $S$ of $D$ and a closed inclusion $e:S\to T$
compatible with $D\to G$. Choose a root datum $Q$ of $(D,S)$ with finite
index type $I$ by `rootDatumExistence`.

Both maximal tori are split. `derivedTorusCentralComplement` supplies a
central split torus whose product with $S$ maps flatly and surjectively onto
$T$. Using this complement and the finite Weyl image of $T$,
[`IsRootDatumOf.derivedRootDatumHom`](../Rational/DerivedRootDatumComparison.md)
identifies the indices $J\simeq I$ by restriction of roots. Its coroot
comparison `IsRootDatumOf.map_corootSpan_derived` gives

$$
e_*(Q.\mathrm{corootSpan}) = P.\mathrm{corootSpan}
\quad\text{in }X_*(T).
$$

Since $e$ is a closed immersion, `RealTorusSpace.cocharacterMapInt_injective`
makes $e_*$ injective, so these two integral spans have equal rank. The
coroot form of `splitSemisimpleRootDatum` gives finite index of the first
span in $X_*(S)$. This lattice is finite free, so `Submodule.finiteQuotient_iff`
gives equality of ranks. The argument allows a nontrivial finite quotient.

Finally `IsRootDatumOf.finrank_lie_eq_torus_add_card` applied to $Q$ gives
$\dim\operatorname{Lie}(D)=\dim\operatorname{Lie}(S)+|I|$.
`IsSplitTorus.finrank_lieKernel_eq_cocharacter` identifies the first summand
with the rank of $X_*(S)$. Substituting both comparisons gives the formula.
The comparison uses `IsRootDatumOf` alone for $P$, so the separate
reducedness hypothesis in the statement is unnecessary for this argument.
