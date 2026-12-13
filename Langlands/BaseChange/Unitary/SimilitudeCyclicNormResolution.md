# Cyclic extension of the similitude norm resolution

Let $K/k$, $P/K$ be extensions of number fields, and let $L/k$ be cyclic
of degree $l$ with generator $\sigma$. Suppose $P\otimes_k L$ is a field.
For a test algebra $R$, use the homomorphism

$$
q_R:(P\otimes_K(K\otimes_k R))^\times\times R^\times
\longrightarrow (K\otimes_k R)^\times,\qquad
(b,c)\longmapsto N_{P/K}(b)/c.
$$

`CyclicNormResolution` asserts the following properties.

* For $R=k$ and $R=\mathbb A_k$, extension to $L\otimes_k R$ identifies
  each of the two groups with the fixed subgroup upstairs. On both upper
  groups each element of cyclic product one has the form $w/\sigma(w)$.
* Let $g\in\ker q_k$. If the principal image of $g$ is a cyclic product
  in the upper adelic source group, then $g$ is a cyclic product of a
  rational element $x_0$ upstairs. One can choose a unit $d_0$ in the
  upper rational target group with $q(x_0)=d_0/\sigma(d_0)$.

Here the cyclic product uses the iterates from $0$ to $l-1$. The last
assertion gives an algebraic reference pair for comparing twisted classes.
It does not assert that $d_0$ is represented by a rational Gram matrix.
This formulation derives from the torus cocycle calculation in L. Clozel,
*The fundamental lemma for stable base change*, Duke Math. J. **61**
(1990), pp. 285–286, (6.6)–(6.11), using the explicit norm resolution of
the similitude centralizer. The statement also allows $P/K$ of degree
other than two.
