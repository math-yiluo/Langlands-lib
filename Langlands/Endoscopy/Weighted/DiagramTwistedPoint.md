# The tame point of the twisted hyperspecial coset

`DiagramTwistedPointStatement` takes the [torus lift](DiagramTorsionCoordinate.md)
to the twisted group. This is the point constructed in Waldspurger,
*L’endoscopie tordue n’est pas si tordue*, 15 May 2006 manuscript,
§5.9(ii), p. 70, with the two origins as in §4.4, p. 49. The weighted
paper cites this lemma as [9], 5.7(ii). See also *À propos du lemme
fondamental pondéré tordu*, §§1.8 and 5.2, pp. 112–113 and 147.

Let \(K\) be the separable closure of the local field \(F\), and take a
[reference diagram](DiagramUnramifiedTori.md) satisfying
`WaldspurgerGroupBound F D.G`. `DiagramOrigin` specifies a geometric
origin \(\delta\) in a twisted space for \(G(K)\), inducing the reference
automorphism \(\theta\) of order prime to the residue characteristic \(p\).
It also gives an unramified integral coordinate \(x\) satisfying the twisted
rationality equation. The action of \(x\delta\) comes from an automorphism
over \(F\) extending to the integral model. Thus \(x\delta\) specifies
the rational hyperspecial coset.

Given the lift \(\rho\) and its transform \(\nu\), the result constructs
[`HyperspecialTwistData`](TransportedTwist.md) with this rational origin
and base \(\eta=s(\rho)\delta\). It places \(\eta\) in the coset and
asserts that \((s(\rho),\theta)\) has order prime to \(p\) in
\(G(K)\rtimes\operatorname{Aut}(G(K))\). The function
`diagramTwistedCoordinate` keeps both entries in this product. For the
image \(g\) of \(g_0\), the equality
\[
  g\eta g^{-1} = t(\nu)\delta
\]
uses `B.conj g⁻¹` because `B.conj a` acts by \(y\mapsto a^{-1}ya\).

The rational action of \(\eta\) extends to the model and restricts on
\(S=T_0\) to \(\beta\). Its connected fixed group is reductive with
an [intersected model](UnramifiedTwistComparison.md), including the
intersections on rational and unramified integral points.
