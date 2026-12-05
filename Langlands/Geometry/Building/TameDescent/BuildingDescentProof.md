# Totally and tamely ramified building descent

`totallyRamifiedTameBuildingDescent` proves
`TotallyRamifiedTameBuildingDescentStatement`, the case of KP Theorem 12.9.2
in which the ramification index of \(l/F\) equals \([l:F]\). The
argument below describes the Lean proof.

The totally ramified case of Kaletha–Prasad (KP), Theorem 12.9.2, has
maximal unramified subextension \(F\) and uses
\(\Theta = \operatorname{Gal}(l/F)\). Let \(G_l\) be the base change
of \(G\) to \(l\) and \(H = \operatorname{Res}_{l/F}(G_l)\).
The group \(H\) is connected reductive by `isConnectedReductive_weilRestriction`.

`weilRestrictionBuilding` (KP Proposition 9.11.1(1)) gives an isomorphism
\(\Phi \colon B(H) \simeq B(G_l)\), equivariant along
`weilRationalPointsEquiv`. It gives the Weil apartment comparison with factor
\([l:F]\), the ramification index in this case.
`weilRestrictionGaloisFixedPoints` gives an action \(\theta\) of \(\Theta\) on
\(H\) and a morphism \(c \colon G \to H\) representing its fixed points.
On rational points, \(\theta(\sigma)\) conjugates coefficients and \(c\)
extends scalars. `eq_weilUnit_of_rationalPoints` identifies \(c\) with
`AffineWeil.unit F l G`.

`exists_equivariantBuildingAction_of_aut` lifts \(\theta\) to a building action
\(\tau\) on \(B(H)\). The isomorphism \(\tau(\sigma)\) is equivariant along
\(\theta(\sigma)\). Conjugating \(\tau\) by \(\Phi\) through
`Equiv.permCongrHom` gives an action on \(B(G_l)\). The rational-point
formula for \(\theta\) and the inverse comparison
`ValuationBuildingData.equivariantBuildingIso_symm` show that the transported
action is semilinear. `galoisBuildingActionUniqueness` identifies it with
\(\rho\), the action in the statement.

The local finite-group fixed-point theorem `finiteGroupLocalBuilding`, which
proves `FiniteGroupLocalBuildingStatement` (Prasad–Yu, Theorem 1.9, over a
nonarchimedean local field), applies to \(H\) with \(\theta\), \(\tau\),
\(c\) and the identity open immersion of \(G\). `IsGalois.card_aut_eq_finrank` identifies the order
of \(\Theta\) with \([l:F]\), which is prime to the residue characteristic
by tameness. Over the maximal unramified extension,
`isCentralSplitToriCentral_baseChange_weilUnit` shows that \(c\) sends split
central tori into the centre of the restricted group after base change.
The theorem gives an injection \(i \colon B(G) \to B(H)\) onto
\(B(H)^\Theta\), equivariant along \(c\) on rational points, with the
fixed-point apartment comparison.

## The embedding

The composite \(\Phi \circ i\) is injective and equivariant along
`rationalExtend` by the rational-point formula for \(c\) and the
equivariance of \(\Phi\). Its image is the \(\rho\)-fixed set since \(\Phi\)
is a bijection that intertwines \(\tau\) with \(\rho\).

`comp_fixedPoint_weil_apartments` composes the chart maps. The torus morphism
in the composite chart is the base change of the fixed-point chart's torus
morphism followed by the Weil chart's torus morphism. In the torus square,
`baseChange_weilUnit_comp_evaluation` cancels the base-changed unit followed by
evaluation, and base change sends the original translating point to its
scalar extension. On the quotient real cocharacter spaces, the base-change
map commutes with the morphism induced by a split torus homomorphism. The
linear comparisons therefore compose with the factor \([l:F]\) from the Weil
comparison.

`KPBuildingAssignment.exists_galoisInvariantMetric` gives an invariant metric
on \(B(G_l)\) using the finite Euclidean product over the action orbit.
`KPBuildingAssignment.hasTameMetricComparison_of_fixedPoints` pulls every
invariant metric back along the embedding. The common fixed set is closed
and contains the ambient midpoints of its points. Equivariance and the
continuity of rational scalar extension give the required isometric action
and continuous orbit maps on \(B(G)\).

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*,
  New Mathematical Monographs 44, Cambridge University Press, 2023.
  Theorem 12.9.2 and its proof (printed p. 464, PDF p. 495), Theorem 12.7.1
  with Remark 12.7.2, Proposition 9.11.1(1) and §4.2.
  Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha and Prasad, *Corrections and additions*, version of 1 November 2024.
  PDF p. 28 corrects the metric result in §4.2, and PDF pp. 47–48 supply the
  corrected facet argument for Theorem 12.7.1.
  Literature ID `kaletha-prasad-2024-corrections`.
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
- Gopal Prasad and Jiu-Kang Yu, *On finite group actions on reductive groups
  and buildings*, Invent. Math. 147 (2002), Theorem 1.9, the local fixed-point
  theorem applied above through `finiteGroupLocalBuilding`, whose Markdown
  page gives the detailed citations. Literature ID
  `prasad-yu-2002-finite-group-actions`.
