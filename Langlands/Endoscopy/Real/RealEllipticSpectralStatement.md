# The subgroup attached to an outer symmetry of a real parameter

[Kaletha, §§4.7–4.8, pp. 24–25](https://arxiv.org/abs/2210.02519v2) describes the spectral construction from a parameter $\varphi$ and a semisimple element $s$ centralizing it. The subgroup inside the L-group is

$$ C_{\widehat G}(s)^\circ\,\varphi(W_{\mathbb R}). $$

Conditions (4.7.6) and (4.7.7) concern the image of the dual group and commutation with $s$. The calculation here relates that construction to the factorization in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3) for the even orthogonal group. We work with group homomorphisms on complex points over the real Weil group. Neutral components use the ordinary pointwise topology on the standard actions. No algebraic group comparison of topologies, pinning, continuity of the L-embedding, or transfer identity is asserted here.

## Changing coordinates

For $g$ in the special orthogonal dual group, `chart g` first acts by $g$ and then passes to the pair coordinates. `pairing_chart` identifies the two bilinear forms. The relation `Matches s g r` means that the chart carries $s$ to the sign operator with a swap on the last pair. This implies $s^2=1$ by `Matches.involution`.

`RealEllipticSpectralStatement` states that if the operators match, conjugation by this chart sends the identity component `identityPart s` of the centralizer in the dual group onto `neutral r` in pair coordinates. This is a change of coordinates assertion. Indeed, preservation of the forms, determinants and commutation transports the centralizers, and the chart and its inverse act continuously on the two function spaces by conjugation. The module leaves this assertion as a proposition.

## Recovering the parameter and the image

`EllipticSpectral.of_discrete` assumes the change of coordinates assertion, the eigenspace description `RealEllipticInvolutionStatement`, complex orthogonal connectedness `ComplexOrthogonalConnectedStatement` in universe zero and the existence `RealEllipticBlockWeilStatement` of the specified block map. It takes an orthogonal section $\varphi$ whose standard representation satisfies the archimedean `IsL` condition, with finite dual centralizer, and any element $a$ of the full parameter centralizer of component $-1$.

The element $a$ gives stability via the intertwiner comparison of `orthogonalSection`. The torus description `realTorusCentralizer.of_stable` then gives strictly decreasing positive ordinary weights $k$, a conjugating element $g$, and the full centralizer in torus coordinates. The sign extension acts by pair scalings followed, on the outer component, by the last swap. Thus `match_outer` gives signs $r$ matching $a$ in this same chart. The discriminant formula permits the block map $\eta$ for $r$.

Write $E$ for `embedding g η`, obtained by conjugating $\eta$ by $g^{-1}$. It is injective over the Weil group. `factor` cancels $g$ in the torus factorization and gives the equality

$$ E\circ\operatorname{sourceParameter}(r,k)=\varphi. $$

On the two odd special orthogonal groups, `push_embedding` and the image calculation of `EllipticProjection.image` give `image_identity` by transport back through the chart. Finally `image_section` identifies the full range with `subgroupSet φ a.val`. For a source element $(b,w)$ one divides on the right by the source parameter at $w$ to reach the fibre at one. Conversely every product of an element in this fibre with $\varphi(w)$ lies in the range. This proves the spectral subgroup formula above in the original coordinates. Both factors centralize $a$ by construction, giving the last assertion of `of_discrete`.
