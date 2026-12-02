# The two multisegment classifications for Kazhdan–Patterson covers

`KPMultisegmentClassificationStatement` states the ordering,
product, multiplicity, isomorphism and exhaustion assertions of
Kaplan, Lapid and Zou, Theorem 7.5. It includes the resulting
classification up to weak equivalence. The two forms use the
irreducible socle of the product of segment socles and the
irreducible cosocle of the product of segment cosocles.

## Hypotheses

The quantifiers use one universe. The field \(F\) has instances
`Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The integer \(n\geq 1\) has `[NeZero n]`
and `hζ : (primitiveRoots n F).Nonempty`. The construction takes
`hn : (n : F) ≠ 0` and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`.
The pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F` equals
`KTheory.hilbertNormResiduePairing hζ` or its inverse, allowing
the two conventions from reversing reciprocity or the arguments
of the antisymmetric Hilbert symbol.

For each `s : ℕ`, `hc s` states centrality of the kernel of
`typeASteinbergProjection s F`, and
`ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F`
satisfies `ψ s (typeASteinbergDefect α x y) = H⁻¹ x y` for each
root \(\alpha\) and \(x,y\in F^\times\). For any `c : ℤ`, put
`K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
`G s := (K s).pointwiseMul (determinantTwist H c)`. Each `D s` is
`LocalSplitData (projection (G s))`, supplying an open local splitting
and the topology `(D s).topology`. The common coefficient character is
`ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`. Write
\(\widetilde G_s\) for the extension of `G s`.

The cocycle `G s` describes the parameter-\(c\) cover in §4.1.
Lemma 4.1 and (4.3a) give its rank-one and block normalization.
`steinbergKPCocycle_equiv` compares the extension of `K s` to
that of `kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`.
By `kpPullbackCocycle_apply` this is the pullback along
\(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\) with the
determinant correction of Banks, Levy and Sepanski, §3,
using the Steinberg symbol \(H^{-1}\).
`powerBruhatKPCocycle_apply` gives the cocycle with parameter \(c\)
after multiplication by the displayed determinant twist.
Kazhdan and Patterson, Proposition 0.1.2 and p. 43, give the open
local splittings used for `D s`.

## Enumerations and representations

Each `KPMultisegment` is a multiset of cuspidal segments with
irreducible genuine bases in positive rank and vanishing normalized
Jacquet modules at proper standard parabolics. Each segment has a
positive reducibility exponent (with the criterion at its two opposite
values) and a finite integer interval of twists as in Definition 7.1.
Total degree is the sum of their degrees with multiplicities.
The first assertion gives, for every such multiset, an enumeration
of that degree with the specified presentations and
`IsPrecedenceOrdered`. Thus no earlier segment weakly precedes
a later segment. Equality of underlying multisegments in the
following assertions is `SameSegments`, which compares the
multisets of supports of isomorphism classes.

In degree \(r\), the predicates in `KPMultisegmentClassificationAtRank`
apply to enumerations of degree \(r\), characters \(\omega\) of
\(Z(\widetilde G_r)\), and genuine smooth representations of
\(\widetilde G_r\) for \(\epsilon\). `IsCompatible` checks (4.7)
on the refined family of cuspidal factors. `IsSocleProduct` and
`IsCosocleProduct` are given by metaplectic tensor products of
segment representations and their normalized induction.
`IsZelevinskySocle` and `IsLanglandsHead` use a permitted
enumeration and the irreducible socle or cosocle of the
corresponding product. The compatibility and product predicates
in degree zero use the prescribed coefficient character and
the empty product on a genuine line. [Product predicates](KPMultisegmentProduct.md)

## Classification in each degree

1. Each multisegment has a compatible character, and the same
   characters are compatible for weakly equivalent multisegments.
2. For each permitted enumeration and compatible character,
   both products \(\zeta(\mathfrak m)_\omega\) and
   \(\lambda(\mathfrak m)_\omega\) exist. Two permitted enumerations
   of the same multisegment and any product realizations for the
   same character give isomorphic products, separately for
   \(\zeta\) and \(\lambda\).
3. For every realization of \(\zeta(\mathfrak m)_\omega\) along a
   permitted enumeration, there is an irreducible socle
   \(Z(\mathfrak m)_\omega\) of multiplicity one, with central
   character \(\omega\). The corresponding assertion for
   \(\lambda(\mathfrak m)_\omega\) gives the irreducible cosocle
   \(L(\mathfrak m)_\omega\). `HasJordanHolderMultiplicity`
   requires a composition series with exactly one factor in the
   constituent's isomorphism class.
4. In each classification, two constituents of degree \(r\)
   are isomorphic exactly when their multisegments are weakly
   equivalent and the characters agree. Here weak equivalence of
   multisegments matches occurrences by `KPCuspidalSegment.IsWeaklyEquivalent`.
   The constituents are weakly equivalent exactly when their
   multisegments are weakly equivalent. The former relation is
   `IsKPWeaklyEquivalent`, which is isomorphism after twisting by
   a character of \(F^\times\) of order dividing \(n\), pulled
   back by projection and determinant.
5. Every irreducible genuine smooth representation admits a
   scalar central character. For every such representation
   with character \(\omega\), there is a multisegment of degree
   \(r\) compatible with \(\omega\) whose socle constituent
   realizes it. There is also such a multisegment whose cosocle
   constituent realizes it. The two existence assertions are
   independent. Scalar action is `HasScalarCharacter` for the
   inclusion of the centre.

Theorem 7.5 also gives identities for smooth contragredients,
with the inverse central character and the multisegment of
dual segments.

## Relation to the source parametrization

Existence of a compatible character in (4.7) follows by extending
the genuine character on the small scalar subgroup of the
ambient centre. The restriction there is the product of the
small scalar actions of the cuspidal factors. These actions are
constant under the twists in Definition 4.2, giving the
compatibility invariance also used in §5.4. The central action
in the third conclusion is inherited from the tensor product
through induction and passage to the constituent. The central
character assertion for arbitrary irreducibles uses Schur's
lemma as in §2.2. A nonzero vector generates an irreducible
smooth representation and its open stabilizer has countable
index in the second-countable cover, giving the countable
dimension for complex Schur's lemma.

For the weak-class conclusion, a determinant twist of order
dividing \(n\) leaves the restricted tensor unchanged and twists
the ambient character. The product construction and its
socle and cosocle commute with this twist, since tensor products
are specified by the restriction and central action and
normalized induction commutes with twisting. Conversely, when
two characters are compatible with weakly equivalent
multisegments, their ratio is trivial on the small scalar
subgroup. By (4.3c) and (4.3g), that subgroup is the intersection
of the centre with the determinant-power subgroup of the
whole cover. The ratio therefore extends to a character on
the finite quotient \(F^\times/F^{\times n}\), as in Remark 4.9.
The isomorphism criterion after twisting gives the two
directions of the weak equivalence criterion. Together with
existence and exhaustion this states the weak-class bijections
in Theorem 7.5 by their representative relations.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The
classification is in Theorem 7.5, p. 1084 (PDF p. 44).
See §2.2, pp. 1044–1045 (PDF pp. 4–5), §4.1, Lemma 4.1,
Definition 4.2 and Remark 4.4, pp. 1061–1064 (PDF pp. 21–24),
Remarks 4.8 and 4.9 and (4.7)–(4.8), pp. 1065–1066
(PDF pp. 25–26), and §§5.2 and 5.4, pp. 1069–1071 (PDF
pp. 29–31). The segment data and weak equivalence are in
Proposition 6.10 and §7.1, pp. 1081–1083 (PDF pp. 41–43).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
