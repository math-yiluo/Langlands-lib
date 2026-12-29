# Projection of the angular lift

This is a dual torus calculation for the maps and dual cochains in Mœglin–Waldspurger I.2.2–3, pp. 29–33. In additive lattice notation, let $r:L\to B$ be a presentation, let $q:L\to\ker r$ be an equivariant surjection, and let $f:L\to M$ be pullback along a torus mapping into the presenting torus. In the enclosing torus setting `KFrame.enclosingDifference` supplies $q$ by the twisting difference, and `KFrame.coverLiftMap` supplies $f$ from the simply connected cover.

For an anti-invariant $d\in B$ and $r(t)=d$, the element $t+\tau t$ lies in $\ker r$. `Difference.exponent` chooses $v$ with $q(v)=t+\tau t$. `variation` pairs the continuous Weil cocycle $k_v$ from `KAngularCocycle` with $b=t(-1)$. The map `project` applies the dual map of $q$ to the cochain and that of $f$ to the point. The angular exponent $v-\tau v$ vanishes under $q$, so the projected cocycle is trivial on the complex subgroup. At $j$ it gives $(t+\tau t)(-1)$. These values and the cocycle law give `project_variation`, identifying the projected pair with `LiftMap.signCycle`. `project_div` computes the resulting change for any pair of cochain and point.

If the composite of $q$ with the relation inclusion is $1-a$, `intertwines` gives

$$ b\,\widehat a(k_v(w)) = k_v(w)\, w(b) . $$

Here $\widehat a$ acts by $a$ on the cocharacter lattice. Evaluating on integral forms turns the composite dual map into division by $\widehat a$. The cycle equation for `halfMap` then implies the identity using $b^2=1$. This is the compatibility between the two corrections needed in the conjugation equation for endoscopic data.
