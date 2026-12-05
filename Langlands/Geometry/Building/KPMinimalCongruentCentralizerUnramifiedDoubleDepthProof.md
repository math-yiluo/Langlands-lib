# The double-depth centralizer Moy–Prasad isomorphism over the unramified field

`minimalCongruentCentralizerUnramifiedDoubleDepthCase` proves
`MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement`, alternatives
(1) and (3) of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*,
Theorem 13.5.1 (1). It applies `unramifiedMoyPrasadAssemblyStatement` to the
Galois-equivariant torus comparison `unramifiedCentralizerTorusGalois`, the
Galois-equivariant root-block comparison `unramifiedRootBlockGalois`, the
ordered factorization `unramifiedMoyPrasadOrderedFactors` and the Lie grading
`unramifiedMoyPrasadLieGrading`, all at the chosen unramified apartment lift of
the centralizer.

## The torus alternative

Let \(K=F^{\mathrm{ur}}\), \(Z=Z_G(S)\) for the maximal split torus \(S\) of
\(G\) in the parahoric datum \(P\), and \(L\) the chosen unramified apartment lift
for \(Z\). Write \(T\) for the torus centralizing the chosen maximal \(K\)-split
torus of \(Z_K\). Both alternatives give \(s\le 2r\). In alternative (3),
transitivity gives \(s\le r+1\), as required by the torus comparison.

In alternative (1), the centralizer of \(T\) in \(Z_K\) lies in \(T\) because
the maximal split torus factors through \(T\). The reverse inclusion follows
from commutativity. The proof uses `isMaximalTorus_of_torusCentralizer_eq` with
this equality of subgroup functors, so \(T\) is a maximal torus of \(Z_K\).
It is maximally split because it contains the chosen maximal split torus.
The base change \(S_K\) of \(S\) is split and has centralizer \(Z_K\).
`isMaximallySplitMaximalTorus_comp_centralizer` therefore makes the composite
\(T\to Z_K\to G_K\) a maximally split maximal torus of \(G_K\).
`unramifiedSharpTorusConjugacy`, applied using a simply connected derived cover
of \(G_K\), gives an isomorphism from \(T\) to the weakly induced torus supplied
by alternative (1). `IsWeaklyInducedTorus.of_iso` transfers weak inducedness to
\(T\).

## Assembly and the coefficient action

At each of the depths \(r\) and \(s\), the proof base changes the model supplied
by `CentralizerModelStatement` to \(\mathcal O_K\). Smoothness follows from
`IntegralModel.isSmooth_baseChange` with the integer-ring algebra and scalar
tower given by the valuation extension. The identities
`ParahoricBuildingData.centralizerModel_unramifiedIntegralPoints` identify the
two groups of integral points with the depth subgroups at
\(x_0=L.e(P.\mathrm{centralizerBuildingPoint})\). These identities and
smoothness supply the model hypotheses of the root-block comparison and
assembly.

Assembly takes the torus and root-block comparisons at the lift, together with
the ordered factorization and the Lie grading. Its action index is
\(\operatorname{Aut}(K/F)\). On rational points the proof uses the monoid
homomorphism underlying `rationalConjugate`. On the Lie algebra it conjugates
the additive equivalence underlying `Lie.baseChangeGaloisEquiv` by
`GenericLie.equiv`. `MulEquiv.coe_toMonoidHom` and the application formula for
this additive action identify the two actions with the coefficient actions in
the comparison statements. The proof transports the pointwise compatibility
equalities along these identifications, retaining the witness root in the
root-block comparison.

The assembled homomorphism has the required surjectivity and kernel by
unfolding the centralizer group and Lie lattice definitions. Transporting
equivariance back to the coefficient actions gives the compatibility clause of
`MinimalCongruentCentralizerUnramifiedIsomorphismAt`.

## Sources

- `kaletha-prasad-2023-bruhat-tits-new-approach`, §13.5 and the proof of
  Theorem 13.5.1 (1), printed pp. 474–476 (PDF pp. 505–507).
  The double-depth construction uses the ordered filtration factors and the
  Lie decomposition, root comparison through Propositions A.5.19 and C.5.1,
  and the torus comparisons of Propositions B.6.9 and B.10.17.
- `kaletha-prasad-2024-corrections`, Appendix B corrections on PDF p. 50 for the
  minimal congruent torus filtration and Galois stability.
