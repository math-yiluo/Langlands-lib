# The cameral point determined by a toral representative

`Langlands.Ngo.Local.DiscToralCameralStatement` concerns a split pinned affine
group over $k$ in good characteristic, with characteristic map $\chi$. Let $M$
be an algebraically closed extension and $Y$ a Lie vector over $M[[X]]$ of
characteristic value $a$ with nonzero root discriminant. Write $\Omega$ for the
separable closure of $M((X))$ with the compatible algebra structures in the
statement. Suppose the image of $Y$ there is conjugate by $g$ to the image
of a specified torus tangent $\xi$, in the convention
$Y_{\Omega}=\operatorname{Ad}(g)\xi$.

There is a cameral lift of `extendArc a` in $\Omega$ with free orbit in the
sense of `HasFreeOrbit`. On each linear coordinate associated with a torus
character $m$, its value is the infinitesimal coefficient of $m(\xi)$.

This is a derived comparison for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.7, pp. 46–47. It identifies the point used to read off the
conductor with a choice of toral representative in the fixed flag dimension
argument. It uses restriction of the characteristic map to the torus, scalar
extension of toral invariants and freeness on the regular generic fibre.
