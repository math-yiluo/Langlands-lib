# Common power pairs for normalized induction

Take a closed semidirect triple $T$ with parabolic $P$, Levi $M$ and projection $q:P\to M$. A `KPLeviDiagram` consists of maps $\alpha:H\to M$, $\beta:H\to\prod_i B_i$ and subgroups $U,S$ of the respective centralizers. Its `pairs` are all $(p,b)$ satisfying
$$q(p)=\alpha(h)u,\qquad b=\beta(h)s$$
for some $h\in H$, $u\in U$, $s\in S$. Moving the centralizing factors past the images of $H$ shows that these pairs form a subgroup, including when $U$ or $S$ is nonabelian. This construction is motivated by the two determinant-power maps into the covered Levi and the product of the block covers.

`presentation` takes the ambient element $p$, the block tuple $b$, and the half modulus of $q(p)$. Thus `factorization` follows by subgroup membership. `lift` gives a pair with prescribed parabolic component and scalar corrections, and `power` uses the Levi section with trivial corrections.

The evaluation lemmas use ordinary normalized smooth induction with trivial radical character. For a compact open subgroup $K$ and $G=PK$, `exists_evaluation` applies to any intertwiner into this induction whose value at a given $K$-fixed vector is nonzero. Evaluate the image function at the identity. The right translation action and left covariance give the weighted transformation law, and `eval_one_mem_fixedVectors` gives invariance by $K\cap M$. If the value at the identity vanished, covariance would imply vanishing on $P$ and right invariance would imply vanishing everywhere. This proves nonvanishing without assuming that the induced representation is irreducible.
