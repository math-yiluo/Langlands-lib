# One volume per stable class on both sides of Poisson summation

Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, pp. 223–224, expands the integral of the Lie theta sum into regular elliptic stable classes. A single centralizer volume multiplies the sum over the rational classes within each stable class. Section 10.11, p. 230, uses Poisson summation to compare the integrals for a test and its Fourier transform.

`FactoredPoissonStatement` gives the corresponding common-volume expansion inside one connected reductive group over a number field. It uses an affine group of locally finite type with finite Lie coordinates, an invariant rational Gram matrix, a standard adelic additive character and a Lie Schwartz test \(f\). Both \(f\) and its Lie Fourier transform \(F\) must have an elliptic projection. These projections can be different.

Let \(U\) be the union of the rational Lie vectors having a nonzero norm-one adelic conjugate value for either test. The vectors in \(U\) are regular, and one can choose countably many stable bases for \(U\). More generally, take any regular set \(P\supseteq U\) and one base \(r_i\) per stable class meeting \(P\), chosen in \(P\). Stable conjugacy here uses an algebraic closure. The indices \(d\) in `LieClasses` range over all rational orbits in the stable class of \(r_i\).

Choose compatible measures \(M_i\) at the bases. Such choices exist. Write \(v_i\) for the total mass of the rational quotient of the stabilizer in the ambient norm-one group. There is a family \(N_{i,d}\) of compatible measures at the rational representatives with these same masses, obtained using stabilizer isomorphisms identifying the principal subgroups. Each \(v_i\) for a class meeting \(U\) is finite and strictly positive.

For **any** such family with the same masses, `HasFactoredSum` holds for each \(h=f,F\) with the same value

\[
\sum_i v_i^{\mathrm{real}}\sum_d J_{N_{i,d}}(h)
  = \int_{G(k)\backslash G(\mathbb A_k)^1} \Theta_f(g)\,dg .
\]

Here \(J\) is the orbital integral in `LieOrbitalMeasures.integral` and \(dg\) is the rational quotient measure induced by ambient Haar measure. Each orbital integral converges absolutely, each unweighted inner family is summable, and the outer family has the indicated sum. The real conversion of an infinite mass is zero. Only classes missing \(U\) could need this convention, and all their orbital integrands vanish on both sides. This formulation neither identifies the coefficient with a Tamagawa number nor asserts finite support of the sums.
