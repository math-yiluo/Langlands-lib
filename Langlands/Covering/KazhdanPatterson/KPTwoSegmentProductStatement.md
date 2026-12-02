# Products of two segment representations

`KPTwoSegmentProductStatement` states the length, irreducibility, socle
and cosocle formulas of Kaplan, Lapid and Zou, Proposition 7.4, for
normalized products of two segment representations on Kazhdan–Patterson
covers. It takes the segment representations and the tensor products
used to form the induced representations as inputs.

## Covers and segments

The quantifiers use one universe. The field \(F\) has instances
`Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The integer \(n\geq 1\) has `[NeZero n]`
and `hζ : (primitiveRoots n F).Nonempty`. The construction takes
`hn : (n : F) ≠ 0` and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`.
The pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F` equals
`KTheory.hilbertNormResiduePairing hζ` or its inverse, allowing the two
choices of convention from reversing reciprocity or the arguments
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
`ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`. In the formulas
below \(\widetilde G_s\) is the extension of `G s`.

The cocycle `G s` describes the parameter-\(c\) cover in §4.1.
Lemma 4.1(1) and (4.3a) give its rank-one and block normalization.
Banks, Levy and Sepanski, §3, obtain the parameter-zero cocycle from
the pullback along \(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\)
and the inverse of the Steinberg symbol on the determinants. Here
the Steinberg symbol is \(H^{-1}\). `steinbergKPCocycle_equiv`
identifies the extension of `K s` with that of
`kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`,
which has this correction by `kpPullbackCocycle_apply`.
`powerBruhatKPCocycle_apply` gives `G s` as the cocycle of
`steinbergKPCocycle` with the twist by \(c\). Kazhdan and Patterson,
Proposition 0.1.2 and p. 43, give the open local splittings
corresponding to `D s`.

The inputs \(\Delta_1,\Delta_2\), and the segment presentations used
in the conclusions, are `KPCuspidalSegment` values. Each presentation
\(\Delta=[a,b]_\rho\) consists of a positive rank \(r_0\), an irreducible
genuine smooth base \(\rho\) of \(\widetilde G_{r_0}\) satisfying
`IsKPQuasicuspidal`, the vanishing of the normalized Jacquet modules
at proper standard parabolics, and integers \(a\leq b\) represented
by `start` and the positive `length`. Its real step \(s_\rho\)
satisfies `IsKPReducibilityExponent`. This requires \(s_\rho>0\)
with reducibility of the product of \(\rho,\rho\nu^s\) exactly
at \(s=\pm s_\rho\), whenever that product is supplied.
The segments use \(\nu_\rho=\nu^{s_\rho}\) and
\(\deg\Delta=r_0(b-a+1)\). `KPSegment.support` is the set of members
as isomorphism classes indexed by rank.

## Products and conclusions

Let \(N=\deg\Delta_1+\deg\Delta_2\) and supply a character
`ω : Subgroup.center (G N).Extension →* ℂˣ`. In the socle part,
supply characters \(\omega_i\) of the centres of
\(\widetilde G_{\deg\Delta_i}\) and genuine smooth \(Z_i\) satisfying
`IsKPSegmentSocle` for \((\Delta_i,\omega_i)\). In the cosocle part,
use `IsKPSegmentHead` with genuine smooth \(L_i\). These predicates
identify the irreducible socle or cosocle of the ascending product of
the members of \(\Delta_i\) for \(\omega_i\).

For positive block sizes \(a,b\) with \(a+b=N\), a product
\((X\times Y)_\omega\) uses the shape
`BlockShape.ofPair a b ha hb h`. Supply a
`NormalizedTwoCocycle.MapData` comparison from the `blockLeviCocycle`
with block cocycles `K`, pairing `H` and parameter `c` to `G N`,
along the block embedding and the identity on the coefficients.
Supply a genuine smooth representation of the covered Levi satisfying
`IsGenuineMetaplecticTensorProduct` for this comparison, the family
`blockPairFamily` with entries \(X,Y\), and \(\omega\). The predicate
requires an irreducible representation with the given scalar action
on the ambient centre and a nonzero morphism from the restricted
block tensor on the determinant-power subgroup. The product is its
`kpNormalizedInduction`. In particular, \(\Pi=(Z_1\times Z_2)_\omega\)
and \(\Lambda=(L_1\times L_2)_\omega\) use the ordered block sizes
\((\deg\Delta_1,\deg\Delta_2)\).

1. If the segments are weakly linked, \(\Pi\) and \(\Lambda\) have
   length two, given by `repLength` of the underlying complex
   representation. If they are outside the weak linkage relation,
   both are irreducible.
2. Take any \(\delta_1\) weakly equivalent to \(\Delta_1\) that
   precedes \(\Delta_2\), and supply a segment \(U\) with support the
   union of the supports of \(\delta_1,\Delta_2\). For any supplied
   segment \(J\) whose support is their intersection, the degree
   equality \(\deg J+\deg U=N\) is a conclusion. For any witnesses
   \(Z_J,Z_U\) and \(L_J,L_U\) of the segment predicates for their
   respective inner characters, the formulas are
   \[
   \operatorname{soc}\Pi\simeq (Z_J\times Z_U)_\omega,\qquad
   \operatorname{cos}\Lambda\simeq (L_J\times L_U)_\omega.
   \]
   The conclusion applies to every comparison and tensor product
   witness for the two indicated products. `IsIrreducibleSocle`
   and `IsIrreducibleHead` express the irreducibility and identify
   the unique irreducible subobject and quotient object.
3. If the intersection is empty, the degree equality is
   \(\deg U=N\). The formulas identify \(\operatorname{soc}\Pi\)
   and \(\operatorname{cos}\Lambda\) with any \(Z(U)_\omega\)
   and \(L(U)_\omega\), respectively. Lean uses `Eq.ndrec` along
   this equality to transport the character to degree \(\deg U\)
   and the representation to degree \(N\).

## Interpretation of the source formulas

The source writes \(\Delta_1\cap\Delta_2\) and
\(\Delta_1\cup\Delta_2\) under weak precedence. These operations
use a representative \(\delta_1\) on the cuspidal line of
\(\Delta_2\) as in Definition 7.3. On that line the support of
\(\delta_1\) is fixed. Indeed, a nonzero integral shift by
\(\nu_\rho\) changes the absolute value of the central character
on a lift of \(\varpi^n I_{r_0}\) for a uniformizer \(\varpi\),
which is central by (4.3b). A weak-equivalence twist from
\(X_n(F^\times)\) is trivial there. The same argument gives distinct
members at distinct positions on the line. The degrees therefore
add by inclusion–exclusion for the finite sets of members. An
empty intersection contributes zero positions, so the product
has just the factor indexed by \(U\) with character \(\omega\).

The tensor product dictionary is (4.8), and §5.2 defines the
product by normalized induction. For irreducible blocks,
Proposition 3.10 identifies the source tensor product by
Lagrangian restriction and induction. Two comparison cochains
differ by a character through the block determinants with values
in \(\mu_n(F)\). It is trivial on the determinant-power subgroup,
so both comparisons give the same restricted tensor, as explained
in `GenuineMetaplecticTensorProduct`.

The paragraph after Definition 7.3 gives the independence of
the weak equivalence classes of a segment's socle and cosocle
from their inner central character. By Definition 4.2 and
Remark 4.4, changing that character thus leaves the restriction
to the block determinant-power subgroup isomorphic. This explains
the arbitrary inner characters in all the two-block products.
The outer character \(\omega\) stays fixed. The tensor witness
encodes its compatibility for each supplied product. The formulas
in this module are implications for the supplied comparisons,
products and union or intersection presentations.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. Proposition 7.4
and the weak-equivalence observation are on p. 1083 (PDF p. 43).
See Proposition 3.10, p. 1051 (PDF p. 11), §4.1, Lemma 4.1
and (4.3), pp. 1061–1063 (PDF pp. 21–23), Definition 4.2 and
Remark 4.4, pp. 1063–1064 (PDF pp. 23–24), Remark 4.8 and
(4.8), pp. 1065–1066 (PDF pp. 25–26), and §§5.2 and 5.4,
pp. 1069–1070 (PDF pp. 29–30). The reducibility exponent and
segment representations are in Proposition 6.10 and §7.1,
pp. 1081–1082 (PDF pp. 41–42).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
