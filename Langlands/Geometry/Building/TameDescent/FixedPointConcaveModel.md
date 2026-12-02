# Finite concave depths and fixed integral models

`MaximalUnramified.FixedPointConcaveModelStatement` gives the model clause of
Kaletha–Prasad Proposition 12.8.5 from the smooth-model existence clause of
Theorem 8.5.2 and descent on generic points. It works over the integers of
\(K=F^{\mathrm{ur}}\) for a finite cyclic action of order prime to the residue
characteristic. The morphism \(c\colon G\to H\) represents the fixed points.
The source and target building data supply maximal split tori \(S\) and
\(S_H\), and the centralizer of \(S_H\) is a torus. The torus map
\(q\colon S\to S_H\) restricts every upper relative root to a lower relative
root. The lower concave function \(f\) is finite on the roots and zero.

For \(y\in A(S_H)\) and \(h\in H(K)\), set
\(Y=hH(K)_{y,f\circ q^*}h^{-1}\). The theorem assumes `IsFixedPointDescent`
for a subgroup \(P\subseteq G(K)\) and \(Y\), namely stability of \(Y\) and
\(P=c^{-1}(Y)\). It proves `HasFixedPointModel` for \(P\) and \(Y\). The
conclusion supplies a smooth ambient model with points \(Y\), and extends
the action to every such model with smooth fixed-point model of \(P\).

## Proof

`restrict_mem_relativeRoots_union_zero` applies the root hypothesis and the
fact that character restriction preserves zero.
`KPApartmentData.IsDepthConcave.pullback` uses additivity of restriction to
transport the three membership premises of the concavity inequality. The
same membership result transports finiteness. Applying
`UnramifiedConcaveModelExistenceStatement` gives a smooth model of \(H\) for
the apartment point \(y\) and the pulled-back function.

The proof composes that model's generic identification with conjugation by
\(h\). The identity isomorphism on the integral group is compatible with
this generic conjugation. `IntegralModel.Iso.map_integralPoints` identifies
the resulting subgroup of \(H(K)\) with \(Y\).
`MaximalUnramified.stableSubgroupFixedModel` extends the action and computes
the fixed model and its integral points using the assumed descent.

The sources are Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Definition 7.3.1, Theorem 8.5.2, Proposition 12.8.5 and Corollary
2.10.11, printed pp. 246, 311, 462–463 and 124 (PDF pp. 277, 342, 493–494
and 155).
