# Semicontinuity of the two Chevalley ranks

`Langlands.AbelianScheme.chevalleyRankSemicontinuity` proves
`ChevalleyRankSemicontinuityStatement`, the formulation of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 5.6.3 for smooth commutative
group schemes. The two ranks exist at every geometric point and depend only
on its image in the base. For every natural number $n$, the loci of abelian
rank at least $n$ and affine rank at most $n$ are open.

The existence and comparison clauses come from `chevalleyRanksWellDefined`.
For a family with geometrically connected fibres, `chevalleyRankOpennessReduction`
reduces the openness of the affine-rank sublevel sets to well-definedness,
the inequality over a discrete valuation ring, and spreading a generic bound
over a domain of finite type over the integers. The latter two inputs are
`chevalleyRankDvrSpecialization` and `chevalleyRankGenericBound`. They use
the closure of a generic affine subgroup and a finite type model of a generic
quotient homomorphism, respectively.

For an arbitrary smooth family $P$, take its smooth relative identity
component $H$, whose fibres are geometrically connected. `ChevalleyLoci.component_eq`
identifies the rank loci of $P$ and $H$ for every predicate on the two ranks.
Indeed the inclusion remains a relative identity component on each geometric
fibre. In either direction `GeometricChevalley.on_component` presents the
same ranks by a quotient of the chosen fibre of $H$. Thus the affine-rank
openness just proved applies to $P$.

Finally the sum of the two ranks is locally constant by
`chevalleyRanksWellDefined`. At a point of abelian rank at least $n$, choose
an open neighbourhood on which the sum is $d$. Here $n\leq d$, and the
intersection of this neighbourhood with the open locus of affine rank at
most $d-n$ contains the point and lies in the desired abelian-rank locus.
This is the argument of `ChevalleyLoci.abelian_open`.
