# Induction in stages

`ParabolicPair.hasParabolicInductionInStages P Q` proves
`HasParabolicInductionInStages P Q` (`InductionBasicStatement`) for every
parabolic pair \(P\) of \(G\) and every parabolic pair \(Q\) of the zero Levi
\(M_P\). This is induction in stages, Knapp, *Representation Theory of Semisimple
Groups* (1986), §VII.2, (7.5), printed p. 171:
\[
  \operatorname{Ind}_P\bigl(\operatorname{Ind}_Q(\sigma \otimes e^{\nu_Q}) \otimes e^{\nu_P}\bigr)
  \cong \operatorname{Ind}_{P'}(\sigma' \otimes e^{\nu'}) .
\]

The witnesses:

- \(P' = \)`P.refinement Q`, with \(e_A = \)`refinementSplitEquiv`
  (\(\mathfrak a_Q \times \mathfrak a_P \cong \mathfrak a'\), \((X, Y) \mapsto X + Y\),
  `coe_refinementSplitEquiv`) and \(e_M = \)`refinementZeroLeviEquiv`
  (\(M_Q \cong M'\), the identity in \(G\), `coe_refinementZeroLeviEquiv`).
- \(A' = A_Q A_P\) and \(N' = N_Q N_P\): `refinement_splitSubgroup` and
  `refinement_nilradicalSubgroup`.
- \(\rho'\) restricts to \(\rho_Q\) on \(\mathfrak a_Q\) and to \(\rho_P\) on
  \(\mathfrak a_P\): `rho_refinement`, \(\rho'(X + Y) = \rho_Q(X) + \rho_P(Y)\), at
  \(Y = 0\) and at \(X = 0\).
- \(\sigma' = \)`refinementCoefficient σ` on the same space, \(U\) the identity, and
  \(\nu' = \)`parabolicRefinementParameter νQ νP`, with
  \(\nu'(X + Y) = \nu_Q(X) + \nu_P(Y)\) (`parabolicRefinementParameter_apply`).
- \(e\) is the inverse of `refinementEquivalence σ νQ νP`, the isometric equivalence of
  `ParabolicRefinementEquivalence` from the direct induction to the iterated one.
  `refinementEquivalence_symm_action` shows that \(e\) intertwines the actions of
  \(G\), using `refinementEquivalence_intertwines`.
- For a smooth vector \(f\) of \(\operatorname{Ind}_{P'}\), the witnesses are
  \(F = \)`stagesSection f` and \(F_g = \)`levelSection g f`
  (`InductionInStagesSections`). Then \(F(g)\) is the class of \(F_g\), and
  \(F_g(m) = f(g m)\) by definition.

The equation \(e(F) = f\) is `refinementEquivalence_symm_embed`, which follows from
`refinementEquivalence_embed`. On the embedded smooth vector \(f\),
`refinementEquivalence` is the compact-picture vector of the outer profile
\(k \mapsto [k_0 \mapsto f(k k_0)]\) (`refinementIsometry_embed`). The embedded vector
\(F\) is the compact-picture vector of its restriction to \(K\). The two profiles agree
pointwise: at \(k \in K\), both are the compact-picture vector of
\(k_0 \mapsto f(k k_0)\) on \(K_0 = K \cap M_P\) (`compactPictureVector_congr`).

The unitarity hypothesis on \(\sigma\) in `HasParabolicInductionInStages` is not
used.

`inductionInStagesStatement` proves `InductionInStagesStatement` by applying
`hasParabolicInductionInStages` to every \(R\), \(P\), \(Q\).
