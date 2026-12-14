# Cancelling the scalar in the period

`virtualNormDescent` proves `VirtualNormDescentStatement`. Write $N_i(b)$ for the ordered product of the first $i$ conjugates. Separating the initial term in the list gives $N_{i+1}(b)=b\sigma(N_i(b))$.

Tensor induction extends the commutation on $M$ to $D u(t)=u(\sigma t)D$ and shows that $F(c)$ commutes with every $u(t)$. Set $T=u(b)D$. Induction now gives $T^i=u(N_i(b))D^i$, so the norm equation and the period hypothesis give $T^r=1$. The operator $T$ still commutes with $F$ and is $\sigma$-semilinear. Apply `virtualCyclicDescent` to its fixed vectors.
