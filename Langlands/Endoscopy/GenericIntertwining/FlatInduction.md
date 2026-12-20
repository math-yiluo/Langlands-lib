# Flat sections and admissibility for a line of normalized inductions

`Langlands.Endoscopy.GenericIntertwining.FlatInductionStatement` concerns both sides of the intertwining operator for a lift `w : Lift D D`. The inducing representations are on one complex vector space, and the translated action is the pullback by `w.levi.symm`. The lift need only normalize the Levi. In particular, no preservation of the positive radical or of the compact subgroup by the representative is required.

Let $G$ be a locally compact nonarchimedean group. Take a `Parabolic` datum $D$ with closed parabolic subgroup $P$, Levi $M$, closed radical and continuous Levi projection $p\mapsto m(p)$. Assume $G=PK$ for a compact open subgroup $K$. Let $a:M\to\mathbb R$ be continuous and additive under multiplication. Suppose

$$\pi_s(m)=\exp(s\,a(m))\,\pi_0(m),\qquad s\in\mathbb C,$$

and suppose $\pi_0$ is admissible. Here `IsAdmissible` includes smoothness and finite-dimensional fixed vectors for every open subgroup.

The two normalized inductions at zero, from $\pi_0$ and from $w\pi_0$, are admissible. Moreover, for any $z\in\mathbb C$ and any section at $z$ in either induced family, there is a family of sections through it whose restriction to $K$ is independent of $s$. This is the `Flat` condition from `GenericIntertwining.Jacquet`.

## Origin and use

The maximal step of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem 6.5.1, Step 4, pp. 116–117, motivates the application to a line of twists. This is a derived compact model result. Compactness of $P\backslash G$ permits use of the normalized induction admissibility theorem. The real exponent pulled back to $P$ vanishes on $P\cap K$, so the factor $\exp((s-z)a(m(p)))$ at $pk$ transports sections from $z$ to $s$. The statement supplies the flat families and admissibility used to test the operator in finite-dimensional spaces. It makes no assertion of analytic continuation or normalization of an intertwining operator.
