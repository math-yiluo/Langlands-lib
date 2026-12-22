# Multiplicities in a component orbit

Arthur's *A stable trace formula I. Local and global expansions*, (2.4) and (2.6), divides by two stabilizer orders in passing from the unipotent coefficient to the coefficient with central character. The following finite group calculation isolates the reindexing used for *A stable trace formula II. Global descent formulas*, (1.4), pp. 12–13.

Take an injection $e:C\to D$ and a homomorphism $\delta:D\to Z$ with $\ker\delta=e(C)$. In the application these are the component map of a central quotient and the central commutator. Let $D$ act on labels $A$ through $\rho$. For $a\in A$, `componentStabilizer` is $D_a$ and `centralLabelStabilizer` is $\delta(D_a)$. The kernel of $\delta$ restricted to $D_a$ is in bijection with $C_a$, for the action $\rho\circ e$. The kernel and image order formula gives `componentStabilizer_card`.

When $D$ is finite, `componentOrbit` lists the distinct labels of $Da$. The orbit–stabilizer equivalence gives $|Da|\,|D_a|=|D|$. For $f:A\to\mathbb C$ constant on $Da$, `componentOrbit_mass` thus gives
$$
 |\delta(D_a)|^{-1}|C_a|^{-1} f(a)=|D|^{-1}\sum_{b\in Da} f(b).
$$
`componentOrbit_sum` applies this to an indexed family of representatives with disjoint orbits contained in a finite set $s$ and covering all its labels with nonzero coefficient. It uses a disjoint union of finite orbits and extends the sum by zero to $s$. This allows $s$ to be a larger local orbit. Identifying the image $\delta(D_a)$ with central translations preserving an arithmetic class requires a separate comparison with the action on labels.
