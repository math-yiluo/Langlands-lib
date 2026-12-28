# A single test for the two perturbation systems

`InductionTestLaws` formalizes the local test step for the induction lemma of Mœglin–Waldspurger, volume 1, II.1.7, pp. 201–202. The translation convention is $f\mapsto f(b\,\cdot)$, implemented by `leftTranslate` at the inverse.

First, for a source Levi inclusion with group map $i$, assume $i(b)$ is central in the larger group. If $g$ is the normalized parabolic constant term of $f$, then $g(b\,\cdot)$ is the normalized constant term of $f(i(b)\,\cdot)$. This equality is pointwise for actual compact tests, including the modulus factor.

Next take `InductionInterval.OrdinaryComparison` at $p,q_i,z,t_i,r,x$. Write $c$ for the normalized constant term from the inducing Levi to the source, and $D_p,D_{q_i}$ for the respective point distributions. There is a single test class $y$ on the inducing Levi such that

* the source level at $r$ on $x$ equals $D_p(c y)$ for all parameters sufficiently near $z$ along the source directions,
* each inducing level at $e_i(r)$ on $x$, evaluated at $t_i$, equals $D_{q_i}(y)$.

This is the common test assertion in `InductionInterval.Specializes` for the fixed parameters and index. The hypotheses include ordinary descent, local representation on the intermediate group, compatibility of the rows and the indicated rational orbit closure condition. They do not assert that every induced orbit has this closure property.
