# Central multipliers and triplets

`triplet_spec` proves `TripletStatement`, the rational chart and dual
multiplier assertions for the triplets of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.1–5.

First consider $i:Z\to H$ and $\pi:H\to W$ with $\pi i=1$,
$Z$ commutative and $xi(z)=i({}^{\pi(x)}z)x$. For a crossed homomorphism
$a$, the cocycle identity gives $a(1)=1$ and proves multiplicativity of
$x\mapsto i(a(\pi x))x$. The multiplier lies in the kernel of $\pi$, so
multiplication by its inverse in each fiber gives the inverse map. Conjugating
the output by $i(z)$ changes the multiplier to the image of
$a(\pi x)z\,{}^{\pi x}(z^{-1})$. When $i$ is injective and $\pi$ is
surjective this detects exactly a change by a coboundary.

Apply this calculation with $H=\widehat G\rtimes W$ and $Z=Z(\widehat G)$.
`dualCentreSections` gives centrality, and the action on torus sections
identifies the star action on the center with conjugation in the L-group.
The cohomological assertion follows from `centralClass_eq_iff`.

For the rational chart, `pinnedTwist.finiteOrder` gives the required order
comparison in both directions. The identity twist has trivial pinned action,
and `pointedSpace` identifies its conjugation with ordinary conjugation.
Every class has a representative by quotient surjectivity. Finally,
`pinnedTwist.changeOrigin` and `OriginChange.fixedCentral` show that the
change of origin preserves both dual action and obstruction. The vanishing
conclusion is `OriginChange.obstruction`.
