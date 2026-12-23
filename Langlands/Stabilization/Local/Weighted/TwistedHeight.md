# Twisted heights and the almost compact semisimple integral

Mœglin–Waldspurger, vol. 1, II.1.6, printed p. 197, defines the projection
of the logarithmic height by
$$
 \exp\langle\chi,H_{\tilde G}(g)\rangle=|\chi(g)|_F
 \qquad (\chi\in X^*(G)^{\Gamma_F,\theta}).
$$
`FixedCharacter` uses rational characters and equality to their pullback
by the twist. `twistedLog` restricts `Endoscopy.localHeight` to these
coordinates. Its normalization is $-\log(q)$ times the integer valuation,
where $q$ is the size of the residue field. `HeightImage` is its actual
image in the function space of real coordinates. The definition makes no
claim about the rank of this group. Joint local constancy follows from
the locally constant projection to the image of the rational valuations.

The rational chart identifies $g\theta$ with $g$. Thus `twistedHeight`
uses the base point $\theta$ as origin in the height torsor. The height
chart's almost compact space requires a common compact open level and
compact support after every finite height cutoff.

For a semisimple equisingular Levi point $p$, let $a$ be the ambient
height of its image. `semisimpleAlmostJ` evaluates the Trace Formula
integral `ParabolicHeights.semisimpleJ` on the compact test
$1_{\{a\}}(H_{\tilde G})f$. This is the point cutoff in II.1.6. It keeps
the given measure on the relative height space for the convex hull volume,
the compatible quotient measure by the neutral centralizer, the factor
$|D^{\tilde G}|_F^{1/2}$ and the weight $\omega(g)$ at the conjugate
$g^{-1}p\theta(g)$, with $p$ here written in ambient coordinates. No
component index is inserted. The character-weighted integrand is zero
if the character is nontrivial on the neutral centralizer.
