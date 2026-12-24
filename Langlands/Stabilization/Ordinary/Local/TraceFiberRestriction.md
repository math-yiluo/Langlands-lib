# Restricting orbital tests to full trace fibers

`orbitalTestGerm` sends a local central-character test first to its ordinary normalized orbital class and then to the quotient by tests with zero evaluations near a parameter set. Use `LocalTestData.Measures` and assume convergence. The measure on the left quotient by the full point centralizer is compatible with the ambient and centralizer Haar measures. Each classical orbital integral is multiplied by the positive square root of the normalized absolute value of the Weyl discriminant. The tests transform by the inverse character under left central multiplication.

`TraceFiberRestrictionStatement` treats a finite place. Let $\pi_i$ on the points of component $i$ consist of traces of rational representations trivial on the prescribed central group. For a compact set $C$ of parameter values let $T$ be the germ map for the restriction of these parameters to strongly regular indices. Then $T$ is surjective and

$$
 T f=0 \quad\Longleftrightarrow\quad
 \exists b\in\ker(\text{all normalized regular orbital integrals}),\quad
 b_i|_{\pi_i^{-1}(C)}=f_i|_{\pi_i^{-1}(C)}\quad\text{for every }i.
$$

The restrictions include singular points. More generally if $b_i(x)=f_i(y_i^{-1}xy_i)$ on these fibers, with one conjugator per component, then $T b=T f$.

This is the restriction argument of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.1(1), pp. 119–120, in ordinary central-character coordinates. It applies to the trace parameters because they are continuous, constant on conjugacy classes and unchanged on passage to the semisimple part. It does not require traces to separate semisimple classes. This identifies a quotient used in the ordinary Shalika term of Arthur, *A stable trace formula III*, §3, pp. 30–31. No stabilization theorem or orbit finiteness assertion enters the statement.
