# Reflected directions and lines in a finite orbit

These two finite-orbit arguments supply geometric steps for the translated chamber estimate motivated by Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436 and 462.

## Finding a positive direction

`cartanWallOrbit` consists of points obtained from a given point by finitely many maps $X\mapsto X-2\alpha_i(X)N_i$. Suppose the seed forms constitute a finite family closed under precomposition by these maps. For a nonzero seed form choose a starting point at which its value is positive. Its values on the orbit belong to the finite set of values of all family members at that starting point. At a maximizer $D$, the change $-2\alpha_i(D)\,\mathrm{seed}(N_i)$ is nonpositive. If the seed is nonzero on every normal, this gives the direction required in `CartanChamberTranslation`.

## Restriction to a line

For a finite complex linear group and a real functional $q$ nonzero on the direction $\alpha$, sum $q(wx)^2$ over all group elements $w$. The sum is constant on each orbit and strictly positive on $\alpha$. On a real line $x+r\alpha$ through an orbit point, its difference from its value at $x$ is $r(c+rp)$ with $p>0$. Hence a second orbit point on the line exhausts the possibilities. This is the pair property used when two exponents agree in the tangential directions of a wall.
