# Pullback of the distinguished generator

`Langlands.Geometry.chernSource` proves `ChernSourceStatement`. Fix a prime
$\ell$ and write $F_X$ for the free module functor over the condensed
$\overline{\mathbf Q}_\ell$ on the pro-étale site of $X$. Put
$M_X=F_X(\mathbf Z_X)$. The proof compares the maps used to transport the
isomorphism $\mathbf 1_S\to M_S$ from the terminal scheme $S$ to every
scheme $X$. It works in the category of modules and requires no exactness
hypothesis on the Kummer sequence.

## Constant sheaves

For an abelian group $A$ and $f:X\to Y$, let $d_f:A_Y\to f_*A_X$ be the
map defined by constant sections and let $a_f:f^*A_Y\to A_X$ be its
adjoint. For every abelian sheaf $B$ on $X$ we have natural bijections
$$
\operatorname{Hom}(f^*A_Y,B)\simeq
\operatorname{Hom}(A,\Gamma(Y,f_*B))\simeq
\operatorname{Hom}(A,\Gamma(X,B)).
$$
The second uses that base change carries the terminal object of the site
of $Y$ to a terminal object of the site of $X$. The same functor of $B$
is represented by $A_X$. To identify the specific comparison, `inverseMap_isIso`
computes the image of $a_f$ under these bijections for $B=A_X$. By the
sheafification adjunction it is the constant section map $A\to\Gamma(X,A_X)$,
which corresponds to the identity of $A_X$. Thus $a_f$ is the isomorphism
given by uniqueness of left adjoints.

Take $g:Y\to Z$ and write $h=g\circ f$. The sheafification adjunction
reduces the composition law for $d_h$ to equality on constant sections.
On each object of the site of $Z$, `direct_section` computes the images
of these sections. Naturality of the sheafification map identifies them
under the isomorphism between successive and single base change. This
proves `direct_comp`. The comparison $c:h^*\simeq f^*g^*$ is conjugate
under adjunction to $g_*f_*\simeq h_*$. Passing to adjoints therefore gives
$a_h=a_f\circ f^*(a_g)\circ c_{A_Z}$ in `inverseMap_comp`.
These calculations adapt the arguments of `ContinuousCoefficientPullbackIso`,
`ProEtaleConstantSectionMapComposition` and `ProEtaleConstantMapComposition`
to abelian sheaves. At $A=\mathbf Z$ the map $a_f$ is `ProEtaleChern.pullInt`,
so we obtain `pullInt_isIso` and `pullInt_comp`.

## Transport from the terminal scheme

Write $s_f:f^*M_Y\to M_X$ for `RationalChern.pullSource` and
$u_f:f^*\mathbf 1_Y\to\mathbf 1_X$ for the forward map of `pullUnit`.
The map $s_f$ is the free module pullback isomorphism followed by $F_X(a_f)$,
so it is invertible. Naturality of that isomorphism at $a_g$ and
`purity_freeFunctorCompUpperStarIso_comp` carry the composition law for
$a_h$ to free modules. With $c$ now denoting the pullback comparison on
modules, `pullSource_comp` and `upperStarComp_hom_app_unit` give
$$
s_h=s_f\circ f^*(s_g)\circ c_{M_Z},\qquad
u_h=u_f\circ f^*(u_g)\circ c_{\mathbf 1_Z}.
$$

Let $b_Z:M_Z\simeq\mathbf 1_Z$ be `basic`, induced by the right unitor
of the coefficient sheaf. The map `fromBase` along $g$ is
$t_g=s_g\circ g^*(b_Z^{-1})\circ u_g^{-1}$. All three factors are
isomorphisms. Substituting the two composition laws and using naturality
of $c$ at $b_Z^{-1}$ gives
$$
s_f\circ f^*(t_g)=t_h\circ u_f.
$$
This is the calculation in `transport` specialized in `fromBase_naturality`.
For $Z=S$ terminal, $g$ and $h$ are the unique maps from $Y$ and $X$ to
$S$. Hence $t_g$ and $t_h$ are exactly the chosen generators $e_Y$ and
$e_X$. This proves invertibility and the asserted equality
$s_f\circ f^*(e_Y)=e_X\circ u_f$ for every $f$.
