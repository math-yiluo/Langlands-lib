# Lifting twists by a finite cyclic norm

`Langlands.Ngo.Counting.LoopNormStatement` isolates an algebraic step in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and the description of classes in Proposition 8.2.5, pp. 143–144. It explains how to lift the torsion condition of §8.1 to a finite cyclic cocycle condition.

Let $\varphi:T\to P$ be a surjection of commutative groups intertwining $\sigma$ and $s$. Assume each element of $P$ is periodic and for every $n>0$ and $k\in\ker\varphi$ the equation $k\sigma^n(d)=d$ has a solution in $\ker\varphi$. In the local application $T$ models loop points over Laurent series with algebraically closed residue field, $P$ the quotient by integral points of the smooth connected model. Periodicity is imposed only on the quotient. The hypothesis on the kernel models Lang's equation over all finite residue extensions.

Write $N_n(a)=\prod_{i=0}^{n-1}\sigma^i(a)$ for `frobeniusNorm`. The class of $p$ in $P/(1-s)P$ is torsion exactly when $p$ lifts to an $a$ with $N_n(a)=1$ and $\sigma^n(a)=a$ for some $n>0$. For any $n\ge 0$ and $a$ with $N_n(a)=1$, the class of $\varphi(a)$ vanishes exactly when $a=d/\sigma(d)$ with $\sigma^n(d)=d$.

Indeed, a relation $p^m=q/s(q)$ with $m>0$ gives $N_r(p)^m=1$ at a common positive period $r$ of $p,q$, hence $N_{rm}(p)=1$. On lifting $p$, the error in this norm lies in the kernel and Lang's equation corrects it by a coboundary. For triviality of a class, lift the coboundary witness and correct the error using the equation with $n=1$. Telescoping the norm gives periodicity of the corrected witness. This statement does not assert Lang surjectivity for a specific group scheme.
