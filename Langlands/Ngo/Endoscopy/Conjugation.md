# Conjugation on the neutral component and the map to the endoscopic outer group

In Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.8, pp. 17–18, the full centralizer acts on the connected centralizer by conjugation. The resulting outer action is $o_H$. This formulation compares that action to `kappaOH`, defined on the positive subgroup of the extended Weyl stabilizer. The use of positive representatives comes from the normalizer argument of Ngô, *Fibration de Hitchin et endoscopie* (2006), p. 46, Lemma 10.1. Here the torus element is arbitrary.

`dualConjugation` sends $(g,a)$ to the pinned lift of $a$ followed by conjugation by $g$. Naturality of inner conjugation gives the compatibility needed for the semidirect product homomorphism to group scheme automorphisms. `dualConjugation_neutral` applies the same naturality to an element in the image of the dual endoscopic group.

`DualConjugationStatement` asks for the comparison on normalizer lifts of $\theta(p)$, for $p$ preserving the selected base. It requires an equality of group scheme maps along any compatible embedding of the connected centralizer. The conjugation map must agree there with the pinned lift of $o_H(p)$ followed by conjugation by a point of the common torus.

`DualConjugationStatement.outer` deduces the assertion up to inner automorphism for every centralizer element $z$ given the positive comparison and a component quotient $\pi$. Choose a normalizer lift $n$ of $\theta(\pi(z))$. It centralizes $\kappa$ and has the same component as $z$. The quotient kernel condition writes $zn^{-1}$ as the image of a point $x$ of the dual endoscopic group. The inner correction for $z$ is then the product of $x$ with the torus correction for $n$, in that order.
