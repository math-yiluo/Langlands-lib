# Imaginary-axis continuation of relative Eisenstein series, from two inputs

The module `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction` derives
`RelativeEisensteinImaginaryContinuationStatement` (module
`Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement`) from two premises:

- `EisensteinImaginaryAxisHolomorphyStatement` (module
  `Langlands.Global.AdelicEisensteinImaginaryHolomorphyStatement`; Lapid 2011, Proposition 6):
  a meromorphic continuation of the Eisenstein series of a square-integrable induced form
  agrees with one whose domain of holomorphy contains the imaginary axis;
- `RelativeEisensteinHolomorphyAutomorphyStatement` (module
  `Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyStatement`; Bernstein–Lapid 2024,
  Theorem 2.3 (1), applied to the Levi \(M_J\)): a pointwise meromorphic function that agrees with
  the relative Eisenstein series of an automorphic form on a regular region takes automorphic
  values on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) at every point of its domain of
  holomorphy.

It states the implication as `RelativeEisensteinImaginaryContinuationReductionStatement` and
proves it as `relativeEisensteinImaginaryContinuationReduction`. It does not prove either premise.

## The statement

`RelativeEisensteinImaginaryContinuationReductionStatement` is the proposition
\[
  \texttt{EisensteinImaginaryAxisHolomorphyStatement}\to
  \texttt{RelativeEisensteinHolomorphyAutomorphyStatement}\to
  \texttt{RelativeEisensteinImaginaryContinuationStatement}.
\]
The three propositions are those of the Library modules named above, unchanged. The implication
holds mathematically for the reasons explained by the Markdown of the conclusion: the continuation
and its holomorphy on the imaginary axis come from the Eisenstein series of the Levi \(M_J\), and
automorphy at imaginary parameters is the second premise at points of the domain of holomorphy.

## The proof

Fix the data of `RelativeEisensteinImaginaryContinuationStatement`: a number field \(F\), \(G\),
`fam`, indices \(L\le J\) (`hLJ`), `t : NestedLeviParabolic fam L J`, \(K\) with the Iwasawa
property for \(P_L\) (`hKL`) and for the minimal standard parabolic, maximality of \(K\) and of
its inverse images in the standard Levi subgroups, `rho`, `hsmooth`, and
\(\psi\in\mathcal A^2_{P_L}\) (`hψ : IsSquareIntegrableInducedForm …`).

1. *Continuation of Eisenstein series holomorphic on the imaginary axis.* The Library theorem
   `eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection` (module
   `Langlands.Global.AdelicEisensteinContinuationInputs`), applied to the Library theorems
   `inducedHarishChandraEquations` and `continuousCuspidalProjectionExistence`, gives
   `EisensteinMeromorphicContinuationStatement.{0}`. The bridge
   `eisensteinImaginaryContinuationBridge` (module
   `Langlands.Global.AdelicEisensteinImaginaryContinuation`) combines it with the first premise
   and with `eisensteinAbsoluteConvergence` into `EisensteinImaginaryContinuationStatement`.
   This is the only use of the first premise.
2. *Compact subgroups.* The minimal standard index `fam.indexOfSimpleRoots ∅` is `fam.bot`
   (`RationalPointFamily.rootSet_empty`). So \(K\) has the Iwasawa property for \(P_J\)
   (`isIwasawaCompact_of_bot`). Its inverse image \(K_M\) in \(M_J(\mathbb A)\) is maximal
   compact by hypothesis. \(K_M\) has the Iwasawa property for the minimal parabolic of the
   intrinsic standard family of \(M_J\) (`intrinsicLevi_isIwasawaCompact`, transported along the
   equality of ranges given by `isRepresentedBy_parabolicHom`).
3. *The intrinsic presentation.* Let \(t'\) be `t.intrinsicPresentation hLJ`. It presents
   \(P_L\cap M_J\) as the standard parabolic `fam.intrinsicStandardIndex J L hLJ` of the
   intrinsic standard family `fam.intrinsicStandardFamily J`. This is the presentation whose root
   presentation defines the regularity condition of the conclusion. The instances that the
   continuation theorem needs for \(t'\) (affineness, finite type, closed immersion) are those of
   that intrinsic family. \(K_M\) has the Iwasawa property for \(t'\)
   (`NestedLeviParabolic.intrinsicPresentation_isIwasawaCompact`). \(K\) has it for the
   composite inclusion of \(P_L\) in \(G\), which is `fam.p L` (`t.inclusion_comp`). The
   parameter twists of \(\psi\) for the two Iwasawa witnesses coincide; the proof generalizes
   over the equality of the morphisms and substitutes.
4. *Hypotheses on \(\psi\) for the continuation.* `rho` restricted to \(M_J\) is a closed
   embedding (`isClosedSubgroup_levi`). \(\psi\) is left invariant under the rational points of
   \(P_L\): these lie in the parabolic quotient subgroup of \(P_L\)
   (`rationalImage_le_parabolicQuotientSubgroup_of_le`), under which \(\psi\) is invariant.
   \(\psi\) is left invariant under \(U_J(\mathbb A)\), since \(U_J\subseteq U_L\)
   (`radical_le_of_le`). Smoothness and \(K_\infty\)-finiteness are part of `hψ`.
5. *Square-integrable slices.* For each \(k\in K\),
   `StandardParabolicFamily.nestedLeviSquareIntegrableInduction` (module
   `Langlands.Global.AdelicNestedLeviSquareIntegrableInduction`) at the origin \(x=0\) of the
   relative split coordinates shows that the normalized slice `normalizedRelativeLeviSlice 0 k ψ`
   is a square-integrable induced form of \(P_L\cap M_J\) for \(K_M\). At \(x=0\) every split
   point in the slice is the identity. The adelic point is \(1\) by
   `relativeSplitAdelicPoint_zero`. The point of the split component with coordinates \(0\) is
   \(1\), because the coordinate equivalence sends \(1\) to \(0\). Its image
   `relativeParabolicSplitPoint J 1` is \(1\). So the slice is \(m\mapsto\)
   `normalizedLeviValue (fam.p J) (fam.l J) ψ m k`, the form that the continuation theorem asks
   for.
6. *The continuation.* `NestedLeviParabolic.relativeEisensteinContinuation` (module
   `Langlands.Global.AdelicRelativeEisensteinContinuation`) is applied to \(t'\). Its inputs are
   the Iwasawa witnesses of step 3, the intrinsic root presentation of \(P_L\cap M_J\) with the
   split component of its index and the maximal split torus of `fam`, the statement of step 1, and
   the hypotheses of steps 2, 4 and 5. Every element of \(K_M\) maps into \(K\) by definition of
   the inverse image. The theorem gives a function \(S\) of \(\mu\in X^*(P_L)\otimes\mathbb C\),
   a set \(D\) containing the imaginary parameters, meromorphy of \(\mu\mapsto S(\mu)(g)\) with
   domain of holomorphy \(D\) for every \(g\), and a real \(R\). For every \(\mu\) whose
   restriction along the ambient parabolic morphism of \(t'\) is \(R\)-regular,
   \(S(\mu)\) is the relative series of the twist of \(\psi\) and that series is summable.
7. *The regularity condition.* The ambient parabolic morphism of \(t'\) is
   `fam.intrinsicNestedParabolicHom hLJ`. Both morphisms composed with the closed immersion
   `fam.p L` give the same morphism to \(G\) (`intrinsicNestedParabolicHom_comp`,
   `ambientParabolicHom_comp`, `t.inclusion_comp`), and a closed immersion is a monomorphism. So
   the restriction of parameters along it is `fam.intrinsicNestedParameterEquiv hLJ`
   (`intrinsicNestedParameterEquiv_toLinearMap`). The regularity of step 6 is therefore exactly the
   regularity of the conclusion.
8. *Conclusion.* \(E=S\) and \(D\) satisfy items 1–3 of the conclusion by steps 6 and 7. For
   item 4, the second premise is applied to the same data, to \(\psi\), which is automorphic on
   \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\) as part of `hψ`, to \(S\) and \(D\), and to the
   regular agreement of step 7. It gives automorphy of \(S(\mu)\) at every \(\mu\in D\), in
   particular at every imaginary parameter.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The derivation is internal to the Library: it combines the Library theorems named above. The
premises carry their own sources: Lapid 2011, Proposition 6 (§8, p. 329) for
`EisensteinImaginaryAxisHolomorphyStatement`, and Bernstein–Lapid 2024, Theorem 2.3 (p. 191),
applied to the Levi \(M_J\), for `RelativeEisensteinHolomorphyAutomorphyStatement`.

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal of
  the American Mathematical Society 37 (2024), 187–234.
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
