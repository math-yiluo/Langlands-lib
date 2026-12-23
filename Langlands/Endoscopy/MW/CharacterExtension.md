# From torus characters to reductive characters

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.5 and I.1.13, attach a character of $G(F)$ to a central Weil class via abelianization. This derived statement isolates the extension from tori by a z-extension argument. It uses central cocycles in the fundamental group model of `WeilPullback`.

Take a characteristic-zero field $F$ with a second countable locally compact Hausdorff ring topology and any continuous $\rho$ from a topologized group $W$ to its absolute Galois group. `TorusLaw` assigns to cocycles for each torus a continuous complex character, multiplicatively, compatibly with pullback along torus homomorphisms and constantly on each coboundary class. `PointContinuous` uses the rational point topology and the usual topology on $\mathbb C^\times$.

`CharacterExtensionStatement` asserts the existence of a unique family with these same properties on all connected reductive groups that agrees with the given law. If $p:H\to G$ is any z-extension, every $x\in G(F)$ lifts to $y\in H(F)$. For every parameter $a$ there exist a torus $T$, a morphism $q:H\to T$ and a torus cocycle $b$ with $q^*b=p^*a$. For **every** such presentation and every lift the answer is
$$
  R_G(a)(p(y))=L_T(b)(q(y)).
$$

The formula is forced by naturality. Its existence is suggested by two facts. The cocenter of $H$ realizes the integral fundamental group of $H$, and the induced torus kernel gives surjectivity on rational points. The law for tori is an input here. The statement applies even to the trivial law and does not assert the local Langlands correspondence or choose its normalization.
