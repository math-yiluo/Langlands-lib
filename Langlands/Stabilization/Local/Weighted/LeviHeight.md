# Affine projection of twisted Levi heights

Mœglin–Waldspurger, vol. 1, II.1.6, printed p. 197, uses the torsor
$G(F)^1\backslash\widetilde G(F)$ of realized heights. `leviHeight` is
the induced map from the Levi torsor in the rational charts of
`SimultaneousTransfer.LeviCoordinates`. This construction follows from
the logarithmic character formula on that page.

Write $i:M\to G$ for the group embedding and $j(m)=i(m)z$ for the
embedding in the chosen coordinates. The square for the twists is
$i\circ\tau=\operatorname{Int}(z)\circ\theta\circ i$. Thus a
$\theta$-fixed rational character restricts to a $\tau$-fixed one,
since inner automorphisms fix rational characters. `leviFixedCharacter`
implements this restriction. Precomposition gives `leviHeightLinear` on
realized heights, using the height of $i(m)$ to witness membership in the
ambient image. The map of the torsors is
$$a\longmapsto \operatorname{leviHeightLinear}(a)+H_{\tilde G}(z).$$
All coordinates are natural logarithms of residue-normalized absolute
values as in `TwistedHeight`.
