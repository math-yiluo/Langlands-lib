# Coinvariant classes from the norm of the marked component

Let $Z$ be the marked component of the normalized split cameral cover with
stabilizer $W'$. Write $J$ for the restriction of scalars of the units of
$Z$ to the curve and choose coordinates $K = J^I$ using a basis of the
cocharacter lattice $N$. For a representation $\rho$ of $W'$ on $N$,
`SplitComponent.relations` is the map $K^{W'} \to K$ with summand at $g$
given by the matrix of $\rho(g)$ acting on units pulled back by $g^{-1}$,
minus the identity.

For a regular mark on a finite cover over a smooth proper geometrically
connected curve and an algebraically closed parameter field,
`degreeRelations` uses `SplitComponent.curve` and
`UnitRestriction.modificationRelations`. The negative degrees identify
the components for $K$ with $N$, and each summand on components acts by
$\rho(g)-1$ since a deck transformation preserves degree.

Given a morphism $q$ from $K$ to the centralizer with the specified norm
formula in the tautological frame over the regular locus, `marked_norm`
applies `hasMarkedNorm_of_regular` to the restricted deck action. This
uses splitting of the deck sections and simple transitivity on the
regular locus. If $q$ also induces a surjection on Picard components with
kernel the image of the relations, `computes` applies `HasMarkedNorm.computes`.
The marked modification of cocharacter $n$ then corresponds to the image
of $n$ in $N_{W'}$. The existence of $q$ and right exactness are hypotheses.

This specializes the degree argument in Ngô, *Fibration de Hitchin et
endoscopie*, Lemma 6.6, pp. 30–32, to the marked cover of *Le lemme
fondamental pour les algèbres de Lie*, §5.4.2, for the computation in
Proposition 4.10.3, pp. 72–73.
