# Transport of simultaneous imaginary directions

`Induction.TransportDirectionsStatement` is a derived lemma for comparing the transport and change of parabolic in Waldspurger, *La formule des traces locale tordue*, §2.8, p. 41. This construction enters Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429. The formulation uses ambient real linear functionals as in `Induction.shiftExponent`.

Fix a source Levi and a target Levi in one real reductive group and a continuous group automorphism $\theta$ carrying the former into the latter. Write $H_P(s)$ for the split coordinate of the Levi projection of an element $s$ of the inducing subgroup of $P$, viewed in the ambient real algebra. For every real linear functional $\xi$ on the algebra there is a single real linear functional $\zeta$ such that
\[
 \xi(H_Q(\theta s))=\zeta(H_P(s))
\]
for every pair of parabolics $P,Q$ with these Levis for which $\theta$ sends the source nilradical subgroup into the target nilradical subgroup, and every $s$ in the source inducing subgroup with $\theta s$ in the target inducing subgroup.

The source direction is chosen before the two parabolics vary. This is possible because the split coordinate on the Levi depends only on the Levi, and the homomorphism between the Levis sends the zero Levi into the zero Levi by pullback of continuous real characters. In particular the simultaneous displacement by $it\xi$ on two target inductions pulls back to a simultaneous displacement by $it\zeta$ on their sources.
