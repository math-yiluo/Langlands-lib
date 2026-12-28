# The torus and centre in a pinned matrix realization

`Langlands.Endoscopy.Cover.PinnedMatrixTorusStatement` supplies the torus
hypotheses used in `MatrixLMapStatement`. It isolates a consequence of a
pinned realization of the dual group needed to implement the change from
the torus complex to a central factor in Kaletha, *Covers of reductive
groups and functoriality*, [arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2),
§2.6 (2.6.2), p. 33, and §3.1, Lemma 3.1.2 and (3.1.4), pp. 46–47.
The assertion about the matrix topology is an auxiliary result for this
realization.

Fix a split pairing $P$ with base $b$, a matrix L-group $B$ over $W$ and
a pinned dual group $D$ realizing the dual based root datum in $B$.
Write $Y$ for the cocharacter lattice of the split torus. Take integral
$W$-representations on $N$ and $Y$ and an intertwiner $f:N\to Y$ mapping
an indicated basis $e_i$ of $N$ to the simple coroots $\alpha_i^\vee$ of $P$.

The statement places the matrices of the pinned torus in `B.dual` and
asserts the following properties of the resulting homomorphism $J$.

* $J$ embeds $\operatorname{Hom}(Y,\mathbb C^\times)$ with its analytic
  topology into `B.dual` with the subspace topology.
* The centre of `B.dual` is exactly the image under $J$ of the kernel of
  restriction along $f$.
* Conjugation by $J(a)$ sends the pinned simple root element $U_i(r)$ to
  $U_i(a(f(e_i))r)$.

Here $W$ is an abstract group. The assertions concern the topology of
the complex groups and the root datum, and impose no continuity condition
on the two lattice actions.
