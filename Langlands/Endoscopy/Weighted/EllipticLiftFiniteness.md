# Finiteness in the full lift coset

`EllipticLiftFinitenessStatement` concerns the elliptic indices in the sums of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§6.2–6.3, pp. 159–164 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). It is an auxiliary formulation using the root equations in a common dual torus.

Use a `PlacedInduction` with `StandardLevis`, either `Twisted` or `Ordinary`. For **every** class in the image of $s Z(\widehat M)^{\Gamma,\hat\theta}$ modulo $Z(\widehat G)^{\Gamma,\hat\theta}$ the statement gives a representative $s z$ with $z$ in the fixed Levi centre and also in the fixed centre of the initial endoscopic group. It asserts finiteness of the subtype `inducedElliptic` cut out in this entire image by the nonzero relative index. In the ordinary case the twist is trivial.

`LiftRootEquations` records the following root data for this assertion.

* Each ambient root of the dual group, written as a coroot of the original datum, has a chosen positive return time under the twist.
* For each root in the induced group one can choose an ambient root restricting to it. On the sum of translates of this ambient coroot over its chosen period, every representative of the class has value with square one. This is the necessary orbit equation allowing either centralizer sign. It does not require the converse root criterion.
* The actions of the induced group and its endoscopic Levi agree on the induced centre in their common torus, in the sense of `PlacedDual.AgreesOnCenter`.

The reason for using the orbit equation is that $z$ is fixed by the twist. For a chosen ambient root its value on $z$ therefore satisfies a power equation of positive degree with right hand side determined by $s$. There are finitely many possible values for each such root. Comparing representatives with identical chosen roots and values reduces finiteness to the fixed-centre index in the definition of ellipticity. This formulation isolates the root-theoretic input from the counting assertion.
