# Cancellation of proper Levi contributions at a fixed level

The proof of Proposition 2.2 in James Arthur, *A stable trace formula III.
Proof of the main theorems*, §2, pp. 18–22, passes from orbital coefficients
at \(V\) to elliptic coefficients evaluated using \(S\supseteq V\). This
module isolates the coefficient calculation. It uses the independent
expansions of *A stable trace formula I*, (2.8), (10.10) and (10.11),
as hypotheses. The level \(X\) of `OrbitalLevis` fixes the unramified
unit for \(G\), the weighted orbital factors for the proper Levi subgroups
and the products at the same \(S\) for all of them.

## The three ranges

`CoefficientCase.Enlargement.EllipticProjection` requires elliptic support
of the invariant and auxiliary inputs at \(S\), together with three
projection properties of products. A product in the ordinary elliptic
range at \(S\) must have first factor in the ordinary elliptic range at
\(V\). The other two conditions are the corresponding implications for
\(\Gamma^{\mathcal E}_{\rm ell}\) and \(\Delta^{\mathcal E}_{\rm ell}\).
They allow zero extension in the formulas below. For example, if
\(\gamma\notin\Gamma^{\mathcal E}_{\rm ell}(G,V,\zeta)\), every term
of the full endoscopic row at \(\gamma\) vanishes by projection and the
support theorem `coefficientRecursion`.

`OrbitalLevis.Level.ParabolicIdentitiesOn E D` consists of the two
identities

\[
\begin{aligned}
 a^{G,\mathcal E}(\gamma)-a^G(\gamma)
   &=a^{G,\mathcal E}_{\rm ell}(\gamma,S)-a^G_{\rm ell}(\gamma,S)
      &&(\gamma\in E),\\
 b^G(\delta)&=b^G_{\rm ell}(\delta,S)
      &&(\delta\in D\setminus\Delta(G_V^Z,\zeta_V),\ G\text{ quasisplit}).
\end{aligned}
\]

Here \(\Delta(G_V^Z,\zeta_V)\) is `A.D.Δ`, the full stable subset of the
extended basis, defined by vanishing on all stably null tests. The induced
global stable domain \(\Delta(G,V,\zeta)\) is `L.Δ`. These sets need not
agree on arbitrary \(D\). See I, pp. 78 and 93.

Each right-hand coefficient is extended by zero off its own elliptic
range. Taking \(E,D\) to be the whole bases gives the coefficient
hypotheses in `ParabolicReduction`. The sets can also be chosen for a
particular test.

## Fixed \(S\)

`levi_row_eq` applies elliptic comparison for a proper \(M\) to each
admissible extended elliptic product \(\mu\times k\) in that group.
Outside the extended range both coefficients vanish, by support and
inclusion of the ordinary elliptic range in the extended one.
If the ordinary coefficient is nonzero, the product itself witnesses
membership of \(k\) in both unramified summation sets. This proves
equality with arbitrary common weights \(r^G_M(k)\).

`proper_rows_eq` multiplies by the restriction coordinate of \(\gamma\)
at \(\mu\), sums over \(\mu\) and applies the same Weyl ratios
\(|W^M_0|/|W^G_0|\) on both sides. Admissibility is needed only when
the restriction coordinate is nonzero. Subtracting (2.8) from (10.10)
therefore cancels the proper terms. The only global coefficient comparison
used in this step is III (1.4) for the **proper** Levi subgroups.

For (10.11), the restriction laws and `orbitalSupport` identify the
induced stable domain with the intersection of the extended domain
and the stable basis. For an index outside the stable basis each proper
term vanishes by the definition of `OrbitalLevis.stableTerm`.
`proper_stable_zero` proves this before summing with the Weyl ratios.

More precisely, the restriction laws give
\[
  \texttt{L.Δ}=\texttt{L.ΔE}\cap\texttt{A.D.Δ}.
\]
Thus inside the induced extended domain `L.ΔE` the two exclusions are
equivalent, as required by I, Proposition 10.3(b). Outside `L.ΔE`,
`Covers` forces the residual coefficient to vanish. The elliptic
indicator is zero there too because `A.C.ΔEell` is contained in `L.ΔE`.
`ParabolicIdentitiesOn.outside_induced_stable` uses both extra hypotheses
to obtain the second identity on \(D\setminus\Delta(G,V,\zeta)\).

`parabolic_identities` combines these arguments with the full rows,
using the projection conditions. It assumes the expansions only in
the relevant extended orbital domains. Outside those domains the
support hypothesis `Covers` gives zero for the orbital coefficients,
and the elliptic indicators vanish. Neither comparison for \(G\) nor
any additional invocation of III (1.2), (1.3) or (1.5) enters this
calculation.

## Tests and enlargement

`ParabolicIdentitiesOn.orbital_difference` proves equality of the
orbital and elliptic differences whenever \(E\) is finite and covers the
four evaluated supports. Finiteness justifies subtraction inside both
sums. `ParabolicIdentitiesOn.residual_sum` proves equality of the
residual orbital sum and the stable elliptic form on a stably null test
when \(D\) covers both evaluated supports. On a stable index the test
evaluation itself is zero. This latter identity uses only termwise
equality, with the `finsum` convention. These are the geometric
equalities used just before applying III, Lemma 2.1.

`eventually_parabolic_identities` takes the coordinatewise eventual
expansions, eventual projection and proper Levi comparisons, the
restriction laws, Weyl finiteness and eventual product support. The
invariant and proper generation hypotheses give `Covers` by
`orbitalSupport`. `productAdmissibility` supplies a threshold for all
the proper products occurring at a given \(\gamma\). Finite intersection
then gives a common threshold for any **fixed finite** \(E,D\).
To use this threshold for a varying level and a fixed test, one still
needs the evaluated supports to lie in those sets at the chosen level.
Finiteness separately at each level would not give uniform containment.

When the expansions (10.10) and (10.11) come from I, Proposition 10.3,
the original set \(V\) must contain \(V_{\rm ram}(G,\zeta)\cup V_{\rm fund}(G)\).
Enlarging \(S\) alone does not supply this hypothesis on \(V\).
The proof at one fixed level states directly which expansions it needs.
It makes no deduction of those expansions from admissibility alone.
