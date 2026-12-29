# The central eigenvalue of a twisted character

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 427–428, define the character by integrating the twisted representation, act on distributions by transposing left differentiation, and assign a parameter to a representation whose ordinary constituents have a common parameter. `TwistedTraceCenterStatement` gives the corresponding eigenvalue formula for an admissible finite-length omega-representation $\pi$ with **unitary ordinary action**.

For a Haar measure $\mu$ there is a unique complex linear functional $\Theta$ on smooth compactly supported tests on the bitorsor with the following properties.

* In every orbit chart at $p$, the trace graph `π.HasTrace p μ f c` holds exactly when $\Theta(f)=c$. In particular the integrated operator exists and is trace class for every test.
* The functional is a distribution in each chart and satisfies $\Theta(f\circ\operatorname{conj}_g)=\omega(g^{-1})\Theta(f)$, where $\operatorname{conj}_g(x)=g^{-1}xg$.
* Suppose each simple subquotient of the ordinary Harish-Chandra module has infinitesimal character $\chi$. For the action $D$ characterized by `IsTwistedCentralTest`, every element $z$ of the complex enveloping center and every test $f$ satisfy
$$
 \Theta(D(z)f)=\chi(z)\Theta(f).
$$

The multiplicity bound for finite-length unitary representations supplies the trace-class and distribution estimates in `OmegaCharacterStatement`. The generalized character of the finite-length module acts by scalars on integrated operators by unitarity. This scalar identity persists after composition on the input side with the twisted operator at $p$ and taking the trace. The common-character hypothesis is only needed for the last property.
