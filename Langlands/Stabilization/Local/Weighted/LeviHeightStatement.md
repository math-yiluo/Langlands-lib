# Geometric constant terms and height cutoffs

`LeviHeightLaws` applies the torsor of Mœglin–Waldspurger, vol. 1,
II.1.6, printed p. 197, to the parabolic terms used in II.1.5(2),
printed p. 195. For the group map $i$ and twisted map $j$, the linear
projection on heights carries $H_M(m)$ to $H_G(i(m))$ and the affine
projection $p$ carries $H_M(m)$ to $H_G(j(m))$, with both heights taken
in the twisted charts. The unipotent radical has height zero. For two
successive embeddings, the affine projections compose whenever the
maps $j$ do.

For compact $f$ and any height multiplier $b$ the consequence is
$$((b\circ H_G) f)_{\tilde P}(m)
 = b(p(H_M(m))) f_{\tilde P}(m).$$
Here the test integral is `ParabolicChart.constant` with the convention
of `Endoscopy.SimultaneousTransfer.ParabolicIntegral`, namely
$$\delta_{\tilde P}(m)^{1/2}\int_{U\times K}
 \omega(k)f(k^{-1}j(m)uk)\,du\,dk.$$
The right multiplication by $u$ is the twisted right action. This is the
convention of Waldspurger, *La formule des traces locale tordue*, §5.4,
p. 125 (`waldspurger-2012-formule-traces-locale-tordue`). See
`ParabolicIntegral` for its distinction from the test formula printed
in MW I.3.1, p. 56. The derivation uses the vanishing of rational
characters on the radical in additive notation, and the constancy of
height under twisted conjugacy. This concerns geometric descent. The
weighted character map of II.1.6 is a separate map.
