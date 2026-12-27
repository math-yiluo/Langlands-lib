# The target of the second parameter map

`DescentLocalClassStatement` concerns the passage from $p'_2$ to $p_2$ in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.4, p. 839. The resulting target is used in the character test of VII.7.9, pp. 899–900.

Fix a torus chart `R` and the local maps $f_i:W_i\to W$. The chart contains the dual centre. Assume the differential $t\mapsto j(t\hat\theta(t)^{-1})$ descends continuously to the first quotient torus. These are the corresponding hypotheses of `DescentEdgesStatement`. The group `R.AmbientClasses f` is the quotient of **all** functions $W\to R.T$ by those whose restrictions are central coboundaries. It lets the chart compute the second parameter using arbitrary lifts.

Use `Endoscopy.MW.CentreCoordinates` for a based root datum $D$ with the prescribed action $s$ on its dual centre. `Endoscopy.MW.CentralH1 D s` takes continuous crossed homomorphisms modulo global coboundaries. For `LocallyTrivial` the convention at each place is

$$z(f_i(v))=y_i\,s(f_i(v))(y_i^{-1}).$$

The element $y_i$ may vary with $i$. The property `CentralImage` identifies a subgroup $H$ of the ambient classes with $H^1(W,Z(\widehat G))/\ker^1(W,Z(\widehat G))$ in these coordinates. It requires a homomorphism `loc` on central cohomology with range $H$, the displayed test for its kernel on cocycle representatives, the induced quotient isomorphism, and agreement with the chart on every matching representative.

Under `CentralClassStatement` and `DescentEdgesStatement`, the assertion constructs such an $H$. Every continuous matrix central cocycle in the chart gives an element of $H$. In particular any second map with the representative formula

$$[t,s_0]\longmapsto [w\mapsto t(w)\hat\theta(t(w))^{-1}s_0\,\sigma_w(s_0)^{-1}]$$

factors uniquely through $H$. Thus character separation at the second edge need only concern this central cohomology quotient. The construction assumes the centre coordinates and leaves arithmetic duality open.
