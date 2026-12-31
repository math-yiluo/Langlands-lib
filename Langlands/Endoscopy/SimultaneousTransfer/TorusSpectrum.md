# Compact bounds on torus coordinates up to conjugacy

This is a geometric compactness argument for the support question in transfer as in Moeglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.2.4, pp. 34–35 and I.4.11(i), pp. 95–96. It is derived here using the norm diagram of `GeometricNorm`, the torus products of `NormParametersProof` and compactness from `CompactSpectrum`. The field is algebraically closed and normed. Local compactness is unnecessary.

## Torus coordinates

For an affine group of finite type and a map from a torus, `CompactSpectrum.torus_power` bounds the points $y$ in the image for which $g^{-1}y^k g$ belongs to a given compact set for some $g$, with $k>0$ fixed. In the closed linear embedding from `StableCompact` with diagonal torus image, both the element and its inverse are diagonal. Apply `diagonal_power` to the compact image and take the compact preimage under the embedding. With a closed immersion of the torus, `torus_parameters` pulls the bound for $k=1$ back to the torus itself.

## The twisted product

`NormChart.compact_power` assumes the twisting automorphism has a positive inner power. For every compact source set $S$ it gives $k>0$ and a compact target set meeting the ordinary conjugacy class of $(x e'^{-1})^k$ for every pair $(x,p)$ related by the chart with $p\in S$. Here $e'$ is the chart's central twisted target point. No regularity condition is used.

Write $i$ and $j$ for the source and target torus inclusions and $\beta$ for the adjoint action at the source origin $e$. The torus power lemma of `NormParametersProof` gives $\beta^k=\operatorname{Int}(i(u))$. Set $P_0(z)=1$ and $P_{n+1}(z)=z\beta(P_n(z))$. `NormChart.sourcePower` is the corrected product $P_k(p e^{-1})i(u)$, formed using `RegularSlice.iterateProduct` from `TwistedCompact`. For $p e^{-1}=g^{-1}i(t)\beta(g)$, induction gives

$$
 P_n(p e^{-1}) = g^{-1}i(t_n)\beta^n(g),
 \qquad t_n=t\,a(t)\cdots a^{n-1}(t),
$$

where $a$ is the action on the source torus. Hence $P_k(p e^{-1})i(u)=g^{-1}i(t_k u)g$. The left side varies continuously with $p$. Using `torus_parameters` on the compact image bounds $t_k u$ in a compact part of the torus. Translating back by $u^{-1}$ and applying $j\circ\xi$ gives a compact set containing $j(\xi(t))^k$ by `ξ_product`. Centrality of $e'$ identifies this last element with a conjugate of $(x e'^{-1})^k$. This is a bound on geometric powers and does not assert rationality of the resulting representatives.
