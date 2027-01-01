# Boundary cancellation with two Jacquet layers

`Langlands.CategoryTheory.RankOneBoundaryStatement` states an internal
categorical criterion for descent through the last differential in relative
rank one. This module gives the statement only.

Write composites of functors from right to left. Let $C,B$ be preadditive
categories and $p:C\to B$, $i:B\to C$, $W:B\to B$ additive functors. Take
adjunctions $p\dashv i$ with unit and counit $\eta,\epsilon$ and
$iW\dashv p$ with unit and counit $\zeta,c$. Require an isomorphism
$s:W^2\simeq 1$ with $Ws=sW$. The natural map
$\kappa_Y=pi(s_Y)\circ\zeta_{WY}$ must give a kernel–cokernel pair

$$ W Y \xrightarrow{\kappa_Y} piY \xrightarrow{\epsilon_Y} Y. $$

Both universal properties are given explicitly, with monicity and epicity
for uniqueness. Suppose every natural transformation from the identity of
$B$ to $W$ vanishes, and $\eta_X$ is monic for every $X$. Take a functor
$F:C\to C$ and a natural $\pi:ip\to F$ presenting the cokernel of $\eta$
pointwise. Then the assertion is that

$$ \theta_X=p(\pi_X)\circ\kappa_{pX}:WpX\longrightarrow pFX $$

is a natural isomorphism, and that

$$ c_X\circ i(\theta_X^{-1})\circ\eta_{FX}=0. $$

Thus the map $ipFX\to X$ in the last formula descends through $\pi_{FX}$
by its universal property.

## Origin

This is a derived formulation of the morphism issue in
`notes/aubert/natural-involutivity.md`, section “What a lift must respect”.
It uses the two-term case of the terminal quotient construction in
`Langlands.Representation.Aubert.General.FaceQuotient` and models $p$ and
$i$ on the family of Jacquet functors and the sum of inductions. The role
of $W$ is to exchange opposite data. The two arrows of the pair model the
open and closed layers of the Jacquet module of induction. To apply this
criterion one must verify the pair, the normalization of the open map by
$\zeta$, and the other hypotheses for the actual categories and maps.

The vanishing condition concerns transformations of the whole category.
It allows individual objects $Y$ to have maps to $WY$. Indeed, the
difference of two natural endomorphisms of $pi$ agreeing on both layers
factors through $\epsilon$ and then $\kappa$, giving just such a natural
transformation $1\to W$. This is why the criterion can address an
extension without choosing a natural splitting.
