# Splitting off an extremal Verma module from a tensor product

For Lie actions $d,d'$ on $V,W$, the condition `HasCentralLieSplitting d d' χ` asks for Lie intertwiners $p\colon V\to W$ and $s\colon W\to V$ with $ps=1_W$ and $sp=d(e)$, where the action is extended to the enveloping algebra and $e$ is central with $\chi(e)=1$. This records the projector in a form compatible with applying cohomology.

Let $M(\nu)$ be a Verma module with generator $m$. Let $F$ have a finite weight basis $b_j$ of weights $\eta_j$, and choose $i$ minimizing $\Re\eta_j(X)$ at the chamber element. Suppose the highest-weight character $\chi$ of $\nu+\eta_i$ differs from that of $\nu+\eta_j$ for every $j\ne i$. Then `hasCentralLieSplitting_verma_tensor` proves the splitting with $V=M(\nu)\otimes F$ and $W=M(\nu+\eta_i)$.

The coordinate map taking $b_i$ to the generator $w$ of $W$ and all other basis vectors to zero satisfies the highest-weight relations of weight $\nu$ in $\operatorname{Hom}(F,W)$. Indeed positive root operators only raise grade, so their images have zero $i$-coordinate. The tensor lift in `HighestWeightVermaLift` gives a surjective intertwiner $p$.

The remaining indices form an upper set. By `HighestWeightTensorSeparation`, a central element $e$ with $\chi(e)=1$ kills the enveloping span of all $m\otimes b_j$ with $j\ne i$. If $E$ denotes its action, then $E(m\otimes b_i)$ has weight $\nu+\eta_i$ and satisfies the positive-root annihilation relations. It defines a Verma map $s$ out of $W$. The composite $sp$ and $E$ agree on every $m\otimes b_j$ and hence on the entire tensor product by `highestWeightTensorSpan_univ_of_cyclic`. Finally $e$ acts as the identity on $w$ and hence on $W$. Intertwining gives $psp=p$, and surjectivity of $p$ gives $ps=1_W$.
