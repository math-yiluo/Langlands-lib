# The improved first term on a model of the fixed torus

`ImprovedFirstStatement` evaluates the refined splitting class at a Galois-fixed point of the dual of the fixed torus over a nonarchimedean local field of characteristic zero. The resulting splitting term is independent of the frame. Its value is preserved by maps of fixed torus models over the ambient torus when the dual points agree by pullback. If the point extends to a Galois-fixed point on the ambient dual torus, the ordinary splitting invariant there gives the same value.

## Formula

Write $K=\bar F$ and let $j:S\to T$ identify $S(K)$ with $T(K)^\theta$ as in `FixedTorus.Model`. Given a `SplittingFrame` $X$ for a twisted pinning and twist-invariant $a$-data, `X.refinedClass j` selects the class $c$ of a locally constant cocycle in $S$ lifting the diagonal path cocycle. Selection uses classical choice. The assertion that it satisfies `X.IsRefinement j` is made under the model hypothesis. The value of `X.term m κ` is

$$\Delta_I^{\mathrm{new}}=\langle c,\kappa\rangle,$$

where $\kappa\in\widehat S^\Gamma$ and the pairing is the Tate–Nakayama pairing `HasTorusValue`. The statement also gives Galois equivariance of the Tits section in the pinning.

## Origin and scope

The formula uses the twisted splitting invariant of Kottwitz and Shelstad §2.2 in their §3.4 definition. The comparison of models is a consequence of transporting the lifted cocycle and applying functoriality of local duality. The ambient comparison uses the image of the refined class in $H^1(F,T)$. This differs from the comparison in §3.5 with the splitting invariant of the fixed group. The datum supplying the frame, the fixed torus model and the point $s_{T,\theta}=\kappa$ is external to this formula.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.2 and 3.4, pp. 4–5 and 7, Proposition 2.2.3 and the definition of the improved first factor.
