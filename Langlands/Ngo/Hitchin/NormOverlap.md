# Agreement of the regular norm on arbitrary overlaps

`DeckTransitive` means that a group of automorphisms of $Z$ over $Y$
acts transitively on geometric fibers above an open $O$ of $Y$. Suppose
$Z$ is étale there. On a test scheme $V$ mapping into $O$, two lifts
$l,l'$ to $Z$ differ locally by constant deck elements.

`DeckTransitive.hom_ext` implements this observation as an equality test
for morphisms from $V$. Each translate of $l$ gives a section of
$V\times_Y Z\to V$ whose image is open by étaleness. Pull these opens
back along the section defined by $l'$. For any point of $V$, passing to
an algebraic closure of its residue field gives a deck element taking one
lift to the other over this field. Thus the pulled back opens cover $V$.
On each such open the second section factors through the translate of the
first, and the projection to $V$ forces the factorization map to be the
inclusion. The lifts therefore differ by this deck element as morphisms
on the open, even for a nonreduced test.

For the split cover and a compatible action and torus chart,
`UnitRestriction.normAt_eq` restricts the two norm sections by
`normAt_natural`, applies `normAt_move` on the resulting opens and uses
`hom_ext` to conclude. This gives the overlap equality for descent of the
induced torus norm in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32, used for *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3, pp. 72–73.
