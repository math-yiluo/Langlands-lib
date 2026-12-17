# From cameral monodromy to the twisted Cartan

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.7, p. 102,
attaches a Weyl element and root valuations to a geometric cameral
lift. Goresky–Kottwitz–MacPherson, *Codimensions of root valuation
strata*, §7.3, pp. 16–17, express the same data by twisted Cartan
series.

Choose $\xi$ primitive of order $|W|$ and an inertia element $\sigma$
acting by this rotation at that level. For $\ell=\operatorname{ord}(w)$,
`rootRotation P ξ w` is $\zeta=\xi^{|W|/\ell}$. This uses the image of
inertia at a finite level through which the monodromy factors.
`HasCameralLabel` asks for a geometric cameral lift $x$ with free orbit,
monodromy $\pi_x(\sigma)=w$ and valuations $m_i/\ell$ on the roots.
The valuation test is `HasScaledOrder` in the geometric generic fibre.

`CameralSeriesStatement` places a lift of a generically regular arc
in the power series ring of its monodromy field. Finiteness over
the invariants gives integrality. The kernel of monodromy fixes the
lift, and its fixed field is the Kummer extension of degree $\ell$.
For the action on functions the equality on a character $\lambda$ is
$$
\sigma(x(\lambda))=x(w\lambda).
$$
The Lie algebra action is contragredient. Thus the coefficient $y_j$
of the resulting series satisfies $\zeta^j w y_j=y_j$.
The nonzero discriminant makes every root order finite.

`RootLabelStatement` asserts that $\sigma$ acts by the indicated
primitive rotation at level $\ell$, and that a quotient arc lies
in `rootStratum F w ζ m` exactly when it has the indicated cameral
label. In the direction from a series to a cameral lift one embeds
the series into the separable closure and uses the same coefficient
identity to read off the monodromy.
