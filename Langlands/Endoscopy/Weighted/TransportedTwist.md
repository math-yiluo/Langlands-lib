# Rational twists and transport of the connected centralizer

`HyperspecialTwistData` describes a chart in a twisted space for
$G(F^{\rm sep})$ over a nonarchimedean local field $F$. The origin
$o$ identifies the rational part with $G(F)o$ and the twisted unit
with $\mathcal G(\mathcal O_F)o$ for the given model $\mathcal G$.
Both use `twistRationalMap`, the embedding obtained by extension of
coefficients. The action of $o$ comes from an automorphism $\beta$
over $F$ extending to the model. A second point $\eta$ (`base`) in
$G(F)o$ acts by an automorphism $\alpha$ over $F$ satisfying
$\alpha^m=1$ for $m>0$ prime to the residue characteristic.

The data include the connected fixed group $D\to G$ of $\alpha$.
Write $N$ for its image on geometric points and
$I=Z(G(F^{\rm sep}))^\alpha N$. The definitions follow Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, p. 152,
with $G$ here equal to the Levi, and *L’endoscopie tordue n’est pas
si tordue*, manuscript §3.1, p. 25.

`TransportedTwistStatement` assumes characteristic zero, a connected
reductive group with reductive model, and `WaldspurgerGroupBound`.
For every $y$ with $\sigma(y)^{-1}y\in I$ for all Galois elements
$\sigma$, it asserts the following facts about
$\xi=y\eta y^{-1}$, written `B.conj y⁻¹ T.base`.

* The point $\xi$ lies in $G(F)o$. Its action comes from an
  automorphism $\delta$ over $F$ with $\delta^m=1$. When $\xi$ lies
  in the twisted unit, $\delta$ extends to the model.
* A connected fixed group for $\delta$ exists. Every such group is
  connected reductive and closed in $G$, and its geometric image is
  $yNy^{-1}$. Its product with the $\delta$-fixed center is $yIy^{-1}$.

Rationality reflects the fact that each defect centralizes $\eta$.
Writing $\xi=h o$ with $h$ rational gives
$\delta=\operatorname{Int}(h)\circ\beta$. For an integral $\xi$ the
element $h$ is integral, which explains the extension assertion.
Geometrically the same action is conjugate to $\alpha$ by
$\operatorname{Int}(y)$, which transports the neutral fixed group.
This comparison allows the local argument of §5.7, pp. 66–68 of
the manuscript, at any integral representative of a surviving class.
