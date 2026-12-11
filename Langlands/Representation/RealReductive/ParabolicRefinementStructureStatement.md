# The Langlands decomposition of a refined parabolic pair

This file states, and does not prove, `ParabolicRefinementStructureStatement`.

## Setting

- \(G\) is a linear real reductive group, given by `R : RealReductiveGroup 𝔸 G`
  inside the units of a finite-dimensional real algebra \(\mathbb A\).
- \(P\) is a parabolic pair of \(G\) with Langlands decomposition
  \(M_P A_P N_P\): zero Levi subgroup `P.zeroLeviSubgroup`, split subgroup
  `P.splitSubgroup` with Lie algebra \(\mathfrak a_P\) = `P.splitPart`, and
  nilradical subgroup `P.nilradicalSubgroup`.
- \(Q\) is a parabolic pair of the zero Levi `P.zeroLevi`, a real reductive
  group in its own right, with decomposition \(M_Q A_Q N_Q\) inside \(M_P\).
- \(P' = \)`P.refinement Q` is the Library's refinement of \(P\) by \(Q\). Its
  split component is \(\mathfrak a' = \mathfrak a_Q \oplus \mathfrak a_P\); the
  linear isomorphism `P.refinementSplitEquiv Q` sends \((X, Y)\) to
  \(X + Y\).
- Subgroups of \(M_P\) are seen in \(G\) through the inclusion
  `P.zeroLeviSubgroup.subtype`. Products of subsets of \(G\) are pointwise
  products.

## Statement

For all such \(G\), \(P\) and \(Q\):

1. \(A_{P'} = A_Q A_P\) as subsets of \(G\);
2. \(N_{P'} = N_Q N_P\) as subsets of \(G\);
3. \(M_{P'} = M_Q\) as subgroups of \(G\);
4. \(\rho_{P'}(X) = \rho_Q(X)\) for \(X \in \mathfrak a_Q\), where
   \(X\) is placed in \(\mathfrak a'\) as \((X, 0)\);
5. \(\rho_{P'}(Y) = \rho_P(Y)\) for \(Y \in \mathfrak a_P\), placed as
   \((0, Y)\).

Here `rho` is the half-sum of the positive restricted roots of a parabolic
pair, counted with multiplicity, as a linear form on its split component.

So \(P'\) is the parabolic subgroup \(M_Q(A_QA_P)(N_QN_P)\) of \(G\), and the
normalizing half-sums of \(Q\) and \(P\) are the two restrictions of that of
\(P'\).

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Chapter VII, §2, item (4), the double induction formula,
printed pp. 170–171. Knapp says: "Let \(MAN\) be a parabolic subgroup of \(G\)
and let \(M_*A_*N_*\) be a parabolic subgroup of \(M\), so that
\(M_*(A_*A)(N_*N)\) is a parabolic subgroup of \(G\)." He then states the
equivalence (7.5) of the induced representations, with exponent
\(\nu_* + \nu\) on \(A_*A\). Items 1–3 make precise the decomposition that this
sentence asserts for the Library's refinement. Items 4 and 5 are the
compatibility of the half-sums that (7.5) uses implicitly: normalized induction
twists by \(e^{\rho}\), so the exponents \(\nu_*\) and \(\nu\) add without any
shift only if \(\rho_{P'}\) restricts to \(\rho_Q\) and \(\rho_P\). Knapp
leaves these facts unproved.

## Use

These are the structural conjuncts of `HasParabolicInductionInStages` (module
`InductionBasicStatement`): there \(P'\) is existentially quantified together
with an isomorphism of split components, which the refinement and
`refinementSplitEquiv` supply, and an isomorphism \(M_Q \cong M_{P'}\) over
\(G\), which item 3 supplies.
