# Counting the fixed pole residues

For the valuation-one exceptional pair over the inertia fixed field,
`PoleCoordinates.card_fixedResidues` computes the pole contribution to
the distinguished class in Halleck-Dubé, Lemma 16.21, pp. 159–160.
Let $q$ be the base residue cardinality. The `residueExponent` is
$q-1$ if the squared root value is a square in the base field and
$q+1$ otherwise.

By `fixedPoles_step` a nonzero residue $x$ must satisfy $x=ax^q$ in the
first case or $x=(ax^q)^{-1}$ in the second, with $a$ a fixed nonzero
residue. Writing $n$ for the indicated exponent, `residueStep_iff`
rewrites each test as $x^n=a^{-1}$. Conversely, $n$ is positive, so a
solution is nonzero. It lifts to a simple pole by `exists_lead`, and the
same test implies that this pole is fixed. Thus `fixedResidues_eq`
identifies the full image of the fixed poles with the set of solutions.

The image of $q$ in the residue field of the inertia fixed field is
zero by the residue inclusion from the base. Consequently the image of
$n$ is $-1$ or $1$. The polynomial $X^n-a^{-1}$ is separable, so its
multiset of roots has no repetitions. The residue field is algebraically
closed by `fixedFieldResidueIsAlgClosure`, giving exactly $n$ roots.

`count_with_torus` applies `count_distinguished` using the integrality
criterion for equality of leading residues. The resulting base coset
count is $n$ plus one if the distinguished class admits a torus
representative, and $n$ otherwise.
