# Descent of a fixed dual point from a maximal torus

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§3.1, 4.2 and 5.6, compares dual centres on a common torus and uses the centralizer parameter in orbital weights. `ParameterDescentStatement` gives the criterion for the restriction of a fixed dual point in that construction.

Let $F$ be any field of characteristic zero, $L$ its algebraic closure and $\Gamma=\operatorname{Gal}(L/F)$. Let $I$ be connected reductive over $F$ and $a:T\hookrightarrow I$ a maximal torus over $F$. Use complex multiplicative characters of the integral algebraic fundamental group for the points of the dual centre. Restriction along the maximal torus induces an injection
$$
 \operatorname{Hom}(\pi_1(I),\mathbb C^\times)^\Gamma
 \longrightarrow \operatorname{Hom}(X_*(T_L),\mathbb C^\times)^\Gamma.
$$
An invariant point $s$ on the right has a unique preimage if and only if $s(\alpha^\vee)=1$ for every geometric root and coroot pair $(\alpha,\alpha^\vee)$ of $(I,a)$. The pairs are read from the actual geometric root data as in `GeometricRoot.pairs`. The assertion is on fixed points, before passing to component groups or factoring out the ambient dual centre.
