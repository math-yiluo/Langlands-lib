# Gluing the comparison of the Aubert action with its dual conjugate

Let $C$ be the full category of finite-length complex smooth representations
of $G(k)$ for a connected reductive group over a nonarchimedean local field.
Use the maximal split torus, generic cocharacter and ordering of simple roots
of [RationalAubertFunctor](RationalAubertFunctor.md). Write $A$ for
`rationalAubertAction` on $C$, and $e:C\simeq C^{\mathrm{op}}$ for
`rationalFiniteLengthContragredientEquivalence` from
[RationalFiniteLengthContragredient](RationalFiniteLengthContragredient.md).
The functor $e^{-1}$ is the smooth contragredient. Put
$E=e^{-1}\circ A^{\mathrm{op}}\circ e$ in ordinary composition order.

For a natural number $t$, let $j_t:C_t\to C$ be the inclusion given by
`ObjectProperty.ιOfLE` on `rationalFiniteRank` from
[RankFaceIso](../Twisted/RankFaceIso.md). An object of $C_t$ has finite
length and every irreducible subquotient lies in a cuspidal series indexed
by a subset of $t$ simple roots. Several association classes can have this size.

`rationalAubertIsoDualConjugateOfRanks` takes, for each subset $I$ of simple
roots, a natural isomorphism

$$
 A\circ j_{|I|} \simeq E\circ j_{|I|}.
$$

It constructs $A\simeq E$. The input is natural on the entire rank category,
including maps between extensions. Only sizes attained by a subset occur.
No equality between choices for different indices is required.

## Construction

The gluing argument derives from `SmoothRep.glueBlockIsos` in
[BlockComparison](BlockComparison.md). `SmoothRep.glueFiniteLengthStrata`
allows the comparison for a support component to be supplied on any full
subcategory containing its finite-length objects. Each projected component
has finite length by `blockFunctor_preservesFiniteLength`, since it is a
retract. Naturality on the projected morphism gives the compatibility for
`glueBlockIsos`, which sums the comparisons using block projections and
inclusions.

`SmoothRep.glueDualConjugate` applies this construction to an additive smooth
endomorphism functor $F$ preserving finite length and to its conjugate by
the smooth contragredient, assumed to preserve finite length as well. The
contragredient is additive by linearity of each functional. First compose
the comparisons with the inclusion into smooth representations. The two
functors then agree definitionally with restrictions of the ambient formulas.
After gluing, full faithfulness of the inclusion, also after whiskering,
recovers the isomorphism in the finite-length category.

For $F$ the rational Aubert functor, `rationalAubertDecomposition` supplies
the components indexed by association classes $q$. For the chosen
representative `q.out`, `rationalAubertSupport_rank` from
[RationalSupportRank](RationalSupportRank.md) puts the finite-length part
of the component in $C_{|q.\mathrm{out}|}$. The construction uses the
comparison indexed by that representative on this component.

Finally `commutationOfDualConjugate` precomposes the result by $e^{-1}$ and
uses the counit of $e$ to obtain $A\circ e^{-1}\simeq e^{-1}\circ A^{\mathrm{op}}$.
`rationalAubertContragredientNaturalCommutation_of_rankComparison` chooses the
rank isomorphisms from their existence and applies this argument, then uses
`nonempty_finiteLengthContragredient_comp_iso_iff` from
[RationalAubertInvolutivityReduction](RationalAubertInvolutivityReduction.md)
to give the ambient formulation of natural commutation. The existence of the
rank isomorphisms remains a hypothesis of this implication.
