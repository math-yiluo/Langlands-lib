# Right averaging on smooth tests

Let $G$ be a real reductive group with Borel structure, $K$ its Cartan maximal compact subgroup, and $X$ a topological twisted space under $G$. Fix a point $\delta\in X$ for the smooth test space `Tests.smooth` and a Haar measure $\nu$ on $K$. Let $a$ be a continuous complex function on $K$ whose left translates span a finite-dimensional space.

`RightAverageStatement` states that

$$
(Pf)(x)=\int_K a(k)f(xk)\,d\nu(k)
$$

defines a complex linear endomorphism of the smooth compactly supported tests. For all $f$, $Pf$ has right types in one finite set $\Lambda$ independent of $f$. If the left types of $f$ lie in a set $\Omega$, the left types of $Pf$ also lie in $\Omega$. These conditions use sums of algebraic isotypic parts.

The statement isolates a step towards simultaneous left and right compact type bounds as in Mœglin–Waldspurger, volume 1, IV.3.4, pp. 461–462, and the compact projections in Delorme–Mezo §7, (7.10)–(7.11). It uses the fact that right translation of an average amounts to left translation of the weight, whereas left translation passes through the average to the test. Compactness of the parameter space gives a common support bound in each chart for a fixed test and permits smooth integration there.
