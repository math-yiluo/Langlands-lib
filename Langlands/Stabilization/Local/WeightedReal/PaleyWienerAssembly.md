# The invariant Paley–Wiener family on compact tests

`PaleyWienerAssemblyStatement` isolates the passage from the two estimates in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.2, p. 470, (1)–(2), to the continuous map into the Weyl invariants on p. 472, before applying the inverse Paley–Wiener transform. It includes passage to all compact tests as on p. 473. The analytic estimate and invariant space are those of IV.1.3–1.4, pp. 430–433.

For each Levi index $a$ let $P_a$ specify an elliptic index set $I_a$, twist dimensions and sizes as in `PW.Data`. The product `PW.Levi.Families P` has one Paley–Wiener space for each $a$. The group $W$ acts on the product by continuous complex linear automorphisms $\rho(\sigma)$. `AxisPoint P` consists of the triples $(a,e,t)$ with $e\in I_a$ and $t$ purely imaginary in the complex parameter space of $e$. Write $A$ for `axisValues P`, restriction to these points.

Let $v(f,y)$ be scalar values for all compact smooth complex tests on a Hausdorff smooth manifold modelled on a finite-dimensional real normed space, and all axis points. The hypotheses are as follows.

* For every compact $K$ and every $a$, there is a complex linear family $F$ on tests vanishing off $K$ satisfying `EllipticEstimates` for some radius $r>0$. This gives entire rows, a bound of exponential type $r$ for each test and row, and uniform rapid decay on imaginary twists controlled in each positive degree by a continuous seminorm on `testsOn V K`. The values $F(f)_e(t)$ equal $v(f,(a,e,t))$ there.
* `AxisSymmetry` requires that for every $\sigma,y$ there be finitely supported coefficients $c_z$ such that for every product family $g$ and test $f$,
  $$
  A(\rho(\sigma)g)(y)=\sum_z c_z A(g)(z),\qquad
  v(f,y)=\sum_z c_z v(f,z).
  $$
  This is a coordinate hypothesis for the Weyl symmetry used on p. 472. It allows a change of basis as well as permutations of the indices and twists.

There is a unique continuous complex linear map $T$ from the full test space with `testTopology V X` into `PW.Levi.fixed P ρ` with $A(Tf)=v(f,\cdot)$. The radii and complex extensions may be chosen separately on different supports. Entire uniqueness on the imaginary axis explains why no compatibility of those choices or global linearity hypothesis on $v$ is needed. In the application $v$ is to be computed from cutoff weighted characters. Establishing their estimates and symmetry, and identifying the invariant space with the invariant test quotient by Paley–Wiener inversion, are separate steps.
