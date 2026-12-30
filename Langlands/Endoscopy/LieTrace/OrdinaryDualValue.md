# The adjusted dual point on an ordinary image torus

Let $T$ be the target maximal torus of the ambient group $G$. Write $G_{\rm sc}$ for the simply connected cover of $G_{\rm der}$ and $T_{\rm sc}$ for the inverse image of $T$ under $G_{\rm sc}\to G_{\rm der}\to G$. The map $p:T_{\rm sc}\to T$ need not be surjective. The splitting and lift terms of the ordinary Lie transfer factor use a parameter on $T_{\rm sc}$. To compare them with characters of rational classes, we construct a fixed dual parameter on $T$ and identify its restriction along $p$.

Write $T_H$ and $T$ for the two tori of `ImageAt`, and $a:T_H\to T$ for the admissible isomorphism. The condition `ImageAt.RealizesDual` on a fixed dual point $r$ says that for every conjugating isomorphism $e_H$ from the pinned torus to $T_H$ over the splitting field, and every pinned cocharacter $\nu$,

$$r(a_* e_{H*}\nu)=\kappa(\ell\nu).$$

Here $\kappa$ is the centrally adjusted point of `OrdinaryDualPoint`. The definition imposes neither closure condition on the field $K$ of the charts.

* `IsAdjustedPoint.existsUnique_realizesDual` assumes `IsAdjustedPoint` and `CarriesRoots`, with $K$ both algebraically closed and a separable closure of $F$, as for an algebraic closure in characteristic zero. It constructs $r$ by transport in one such chart. The character $\kappa\circ\ell$ kills the endoscopic coroot span by `IsAdjustedPoint.subsystem`. Comparing a chart with its Galois transport gives a normalizer element. Its effect on the cocharacter lattice is trivial modulo that span by `IsNormalizingPoint.sub_mem_corootSpan`. Together with the Galois condition on $\kappa$ and rationality of $a$, this gives fixedness. The same coroot calculation compares any two charts. Surjectivity of cocharacter transport gives uniqueness.

The following two results assume that $F$ is a nonarchimedean local field and $K$ is a separable closure of $F$. They take a realizing $r$ as an input and do not require $K$ to be algebraically closed.

* `FactorChoice.restriction_eq` uses `FactorChoice.transport_eq` and admissibility to compute both the original parameter and $r$ in the same ambient chart. They agree on the ambient coroots by `IsAdjustedPoint.coroot`. Transport of the root datum and `Choice.corootImage_eq_corootSpan` identify the span of these coroots with the image of the cocharacter lattice of the inverse image torus $T_{\rm sc}$.
* `Diagram.AbsoluteValue.pairing` extracts the two cocycles of `OrdinaryAbsolute` and `IsDeltaIValue`. For the projection $p:T_{\rm sc}\to T$, splitting cocycle $s$ and lift cocycle $t$, it gives the absolute value as the Tate–Nakayama pairing of $r$ with $p_*([s]/[t])$. The proof uses multiplicativity of the pairing and `hasTorusValue_torusH1Map`. The numerator uses the transported root values and the denominator uses the lift in the diagram. Identifying this quotient with a class measured from a pinned base point is a separate issue.
