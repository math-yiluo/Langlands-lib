# Levi heights in global character coordinates

`Langlands.Stabilization.Conventions.LeviHeightStatement` compares the
adelic logarithm with the projected local sum, including the correction in
Mœglin–Waldspurger, VI.1.1. It works on an affine group scheme $M$ over a
number field $k$. For the application take the Levi and let $\delta$ be
the automorphism from a rational origin of the twisted Levi. Write a point
in this chart as $x\dot\gamma$ with $x\in M(\mathbb A_k)$. The statement
uses the coordinates $x$ and $\delta$. It does not need a choice of
parabolic or an Iwasawa decomposition.

## Normalizations

Arthur (2013), pp. 121–122 and 124, uses the exponential identity
$$e^{\langle\chi,H_M(x)\rangle}=|\chi(x)|_{\mathbb A}.$$
Here the left pairing before exponentiation is `characterLog k M x χ`
and the right hand side is `characterNorm`. Thus the sign in front of
the logarithm is positive, with the usual local multiplicity at
complex places. Arthur's $H_P(nmk)$ uses this $H_M$ at $m$.

In MW I, II.1.6 p. 197 and IV.1.1 p. 424, take the height on the group
and use the rational characters fixed by $\delta$. In Lean these are
`invariantCharacter δ`, defined by pullback. In these coordinates the
map to the global twisted height space is dual to restricting the test
characters to the global invariant ones. Pairing a local term with such
a character therefore only requires evaluating the character locally.
`projectedLocalLog` computes the real logarithm of the normalized
`localCharacterNorm` on the actual local coordinate. This equals the
adelic pairing on the element inserted at the one place. The sum
`mwLeviLog` over all places is finite on each character and equals the
Arthur pairing there. It is unchanged under $x\mapsto\delta(x)$ or
$x\mapsto xy$ for rational $y$. In particular the change in the group
coordinate from changing a rational origin has zero global logarithm.
At the identity twist every rational character occurs and the same
formula gives the unrestricted ordinary height. No twisting character
$\omega$ occurs in either height.

## The sign in the finite-set formula

In MW II, VI.1.1 pp. 592–593 the global height of a rational point is
zero. At an unramified omitted place the affine local height instead
uses the point of the hyperspecial subset as zero. Write $V$ for all
infinite places together with a finite set $S$ of finite places. For
$v\notin V$ let the chosen local origin be $z_v\dot\gamma$ and the
compact subgroup be $K_v$. In this chart the hyperspecial subset is
$K_v z_v\dot\gamma$. The coordinate of $\dot\gamma$ relative to the
local origin is $z_v^{-1}$. Take $z$ adelic and write $L_v$ for the
projected logarithm at $v$, evaluated at one invariant character.
Then `mwFiniteLog` is the coordinate of MW's $\tilde p_V$,
$$\sum_{v\in V} L_v(x_v)-\sum_{v\notin V}L_v(z_v^{-1}).$$
For any completion satisfying $x_v z_v^{-1}\in K_v$ outside $V$,
this is the adelic pairing at $x$. Compactness suffices for this
comparison. The statement uses the given adelic coordinates and
compact subgroups. It makes no existence assertion for the local
models. The subtraction and the inverse in the second term reflect
two separate choices in the affine formula.

## Sources

- Arthur, *The endoscopic classification of representations*, §3.1 pp. 121–122, 124. `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, II.1.6 p. 197 and IV.1.1 p. 424. `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
- Mœglin–Waldspurger, vol. II, VI.1.1 pp. 592–593, definition of $\tilde p_V$. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
