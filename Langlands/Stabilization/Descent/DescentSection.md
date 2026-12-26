# A global datum from lifted torus coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed p. 837 (the normalizer cocycle), p. 839 (the map $p_2$)
and pp. 841–842, (2), (3) and the split extension following (3).

`DescentLift` uses the matrix realization of the L-group. Its `T` records
the abelian subgroup used for $\widehat S$. The continuous homomorphism
$r$ represents $(\widehat r_S(w)\widehat n_G(\omega_S(w)),w)$ in the matrix
coordinate, including the pinned Weil action. Thus $w_S(x)=r(w)x r(w)^{-1}$.
In this model $\widehat\theta$ acts by conjugation by `L.twist`, which commutes
with $r(w)$. The two lifts are $s\in T$ and a continuous crossed homomorphism
$t=t_S$ for $w_S$.

`DescentSectionStatement` uses exactly the sign in (2). Write

$$b(w)=t(w)\widehat\theta(t(w))^{-1}s\,w_S(s)^{-1},\qquad
c(w)=t(w)^{-1}r(w).$$

If $b$ takes values in $Z(\widehat G)$, it is a continuous central cocycle and
$(s\widehat\theta)c(w)=b(w)c(w)(s\widehat\theta)$, the matrix form of (3).
Given closedness of the dual group, semisimplicity of the twisted matrix and
local equality of the cohomology classes of $b$ and a prescribed cocycle $a$,
the result produces a `GlobalEndoscopicDatum` with representative $b$.
Its section has matrix $c$ and its full subgroup is given by
$(x,w)\in\mathcal G'\iff x c(w)^{-1}\in\widehat G'$. The definition of the datum
identifies $\widehat G'$ with the connected centralizer of $s\widehat\theta$.
Local equality allows the globally locally trivial ambiguity in $p_2$.

This is a step in constructing an inverse to the parameter map. The normalizer
section, lifts, centrality and local class conditions are inputs. No lifting
surjectivity, unramifiedness, ellipticity, relevance or bijection with $J(H)$
is asserted here.
