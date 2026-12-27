# The twisted centre at a pinning

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4, first fix a pinning $\mathcal E$. They take the elements $x$ of the twisted space for which $\operatorname{ad}_x$ preserves $\mathcal E$, then quotient by conjugation under the centre. `CentralFibreStatement` concerns this construction at a single pinning on geometric points.

Choose a chart with automorphism $\alpha$ of a connected reductive group over an algebraically closed field. Write $X$ for its group of points, $\theta$ for the action of $\alpha$ on $X$ and $P$ for the action of the pinned lift of its based automorphism. The type `Fibre θ P` consists of the coordinates $x$ satisfying
$$
x\theta(g)=P(g)x\quad(g\in X).
$$
The first part asserts nonemptiness and identifies this equation with the existence of a `SplitPinning.Iso` inducing $\operatorname{ad}_x=\operatorname{Int}(x)\circ\alpha$ on the group scheme. In particular it applies to the pinned origin in a geometric norm chart.

The second part works for any group $X$ and any pair of automorphisms for which the fibre is nonempty. On that fibre the left and right operations of $Z(X)$ are $zx$ and $x\theta(z)$. The type `Classes` takes the quotient by `Related`, which sends $x$ to $zx\theta(z)^{-1}$ for $z\in Z(X)$. Two points give the same class exactly when related. The two operations descend to equal operations of
$$
\operatorname{Coinvariants}(\theta)=Z(X)/(1-\theta)Z(X),\qquad (1-\theta)(z)=z\theta(z)^{-1}.
$$
Both before and after taking the quotient, the operations form a `TwistedSpace`, so each is simply transitive and they commute. The statement does not choose a rational element of the twisted centre.
