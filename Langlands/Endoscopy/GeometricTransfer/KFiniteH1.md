# Finiteness of rational classes for real strongly regular points

For the real K-space indexing in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92, `regularClassFintype` provides a finite type of rational orbits in the geometric conjugacy class of a strongly regular point. `finite_transversal` gives a finite subset of this geometric orbit containing exactly one point up to rational conjugacy for each orbit, over the whole disjoint union of components.

The proof uses `KFrame.rationalClassEquiv` from `KCentralH1` and the following finiteness result for the **full** centralizer. The assumptions on a `RegularModel` give a smooth affine commutative group with torus identity component. No connectedness assumption on the full group is needed.

## First cohomology

`finite_toric_h1` proves finiteness of real first Galois cohomology for every smooth affine commutative group $Z$ with torus identity component $T$. Let $L$ be an algebraic closure of the reals. Its Galois group $\Gamma$ is finite since $L$ embeds into the complex numbers. Put $d=|\Gamma|$.

* The torus splits over $L$ by extending a finite Galois splitting field into $L$. In the resulting coordinates, $T(L)$ is a finite product of copies of $L^\times$. Every element is a $d$-th power, and each equation $t^d=b$ has only finitely many solutions.
* Choose one lift $r_i$ of each geometric component. Every $x\in Z(L)$ has the form $j(t)r_i$ for the inclusion $j$ of the torus. This gives a finite cover by translates of the $d$-th powers. For fixed $i$ and $y$, the equation $(j(t)r_i)^d=y$ determines $t^d$ uniquely if it has a solution, by commutativity and injectivity of $j$. Thus all the power fibers are finite. These two consequences are proved by `power_data`.
* Apply `TorusH1.finite_representatives` to the Galois action on $Z(L)$. That finite-group argument changes a cocycle by a coboundary so that the $d$-th powers of its entries are determined by a representative modulo $d$-th powers. The two finiteness properties above then give finitely many representatives. The coefficient equivalence transports these representatives to `SchemeH1`, using discreteness of $\Gamma$ and `continuousFiniteRecovery` for the reverse conversion.

## Orbits

Apply this result to the full twisted centralizer and then take the subset `classFiber`. Transport its finite type along `rationalClassEquiv`. Taking a representative of each element of this finite quotient gives the asserted transversal, with uniqueness by equality of the quotient classes.
