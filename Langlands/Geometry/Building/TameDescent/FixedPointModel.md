# Integral models of fixed points of a finite cyclic action

`MaximalUnramified.StableSubgroupFixedModelStatement` concerns a
nonarchimedean local field \(F\), its maximal unramified extension \(K\),
and the integers \(R=\mathcal O_K\). A finite cyclic group \(\Theta\) of
order prime to the residue characteristic acts on a \(K\)-group \(H\).
The inclusion \(c\colon G\to H\) represents the fixed points of that action.
Suppose \(Y\subseteq H(K)\) is stable, \(P=c^{-1}(Y)\) in \(G(K)\), and a
smooth integral model of \(H\) has section image \(Y\). The theorem
`MaximalUnramified.stableSubgroupFixedModel` gives `HasFixedPointModel`.
For every such ambient model, the action extends and its fixed points
are a smooth model of \(G\) with section image \(P\).

This is the model comparison used in Kaletha and Prasad, Proposition 12.8.5,
printed pp. 462–463 (PDF pp. 493–494), with the hypothesis order in the authors'
corrections of 1 November 2024, PDF p. 48. The argument uses extension of
morphisms from Corollaries 2.10.10–11, printed p. 124 (PDF p. 155), and
the smooth fixed subgroup construction as in §12.2.3(1), printed p. 440
(PDF p. 471). The ambient existence premise in the Moy–Prasad application
comes from the construction of the model attached to the concave function.

Let \(M\) be a smooth model with section image \(Y\). Stability ensures
that each generic automorphism and its inverse preserve the section image.
The strictly Henselian extension theorem, instantiated over \(R\) by
`fixedField_hasSmoothHomExtension`, extends both morphisms to \(M\).
`IntegralModel.nonempty_actionLift_of_stable` packages the resulting automorphisms and uses generic rigidity to give the action laws on \(M\).

The map on residue fields sends the group order to a nonzero element, so
the order is a unit in \(R\). The theorem `cyclicFixedSubgroupSmooth`
gives a closed smooth subgroup \(C\subseteq M\). For any test scheme over
the generic base, the base-change point equivalence identifies the range
of \(C_K\) with the fixed points, using the compatibility of the generic
identification of \(M\) with the two actions. The generic inclusion of
\(C_K\) and \(c\) thus represent the same generator equalizer in \(H\).
`isoOfIsRepresentedBy` gives their compatible isomorphism, which equips
\(C\) with the generic identification required for an integral model of \(G\).

Naturality sends every integral section of \(C\) to one of \(M\), so its
generic point belongs to \(c^{-1}(Y)\). Conversely, a point of \(c^{-1}(Y)\)
maps to a generic point of an integral section of \(M\). This integral
section is fixed because its generic point is fixed and the integral-point
map is injective. It therefore factors through \(C\), and monicity of \(c\)
identifies the resulting generic point with the original point.
