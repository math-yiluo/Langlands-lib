# Matching the roots of corresponding regular charts

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeTriple` proves
`exists_triple_root_equiv`. Let $T$ be a `LeviTriple A B` over $F$ with algebraic
closure $K$ of characteristic zero, and let both groups be connected reductive. Let $z$
and $w$ be rational elements with `T.IdentifiesCentralizers X z w e` for a regular toral
point $X$. Let $C_A$ and $C_B$ be regular charts of $z$ and $w$ whose tori split over $K$.
There is a bijection $\varphi$ from the roots of $C_B$ to the roots of $C_A$ such that

- $\varphi(\sigma\beta)=\sigma\varphi(\beta)$ for every $\sigma\in\operatorname{Aut}(K/F)$,
- $\varphi(-\beta)=-\varphi(\beta)$,
- there are nonzero $c_\beta\in K$ with
  $d\beta(v_B)=c_\beta\,d\varphi(\beta)(v_A)$ for every rational tangent $v_A$ of $C_A$
  and every rational tangent $v_B$ of $C_B$ whose image is the image of $v_A$ under $e$.

## Proof

The identification of centralizers supplies conjugators $g,h$ with
`AtTorus A g z X` and `AtTorus B h w (T.lieMap X)`. It also gives, for every centralizer
direction $V$, a toral point $U$ with `AtTorus A g V U` and `AtTorus B h (e V) (T.lieMap U)`.
Choose toral points $U^A_v$, $U^B_{v'}$ for the chart tangents
(`IdentifiedCentralizersProof.exists_toral`). Let
$\Phi_A,\Phi_B$ be the root bijections of `exists_root_equiv`, and put
$\varphi=\Phi_A^{-1}\circ\tau\circ\Phi_B$ with the index bijection $\tau$ of the triple.

For related tangents, uniqueness of toral points gives $U^B_{v_B}=j_*U^A_{v_A}$
(`T.lieMap`). Let $k=\Phi_B(\beta)$. By `DiscriminantRatioProof.lieMap_root`,
$$
d\beta(v_B)=(j_*U^A_{v_A})(\beta_k)=b_k\,U^A_{v_A}(\alpha_{\tau k})
 =b_k\,d\varphi(\beta)(v_A),
$$
so $c_\beta=b_k$, which is positive by `ScalesRoot`.

Every chart tangent of $C_A$ has a related tangent of $C_B$, by `chart_surjective` for
$C_B$. Galois equivariance of chart values (`chartValue_galois`) then gives
$b_{k'}\,d\varphi(\sigma\beta)(v_A)=b_k\,d(\sigma\varphi(\beta))(v_A)$ for all $v_A$.
Here $k'$ is the index of $\sigma\beta$ and $\sigma$ fixes the rational scales.
`eq_of_pos_smul_chartValue` gives $\varphi(\sigma\beta)=\sigma\varphi(\beta)$. Negation
is identical, with `chartValue_neg`.

The scaling relation $j^*\beta=b_\beta\,\alpha$ comes from J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue* (15 May 2006), §1.7 (1)(b), p. 13.
Since $c_\beta$ is independent of the tangent, [the proof of `gamma_change`](NonstandardChangeGamma.md)
can cancel it when comparing the two ratios of root values.
