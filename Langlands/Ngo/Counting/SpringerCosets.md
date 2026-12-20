# Geometric affine Springer points in integral cosets

`Langlands.Ngo.Counting.SpringerCosetsStatement` relates the framed torsors
in the geometric affine Springer fibre to the loop representatives in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3 and the proof of
Lemma 8.2.6 on p. 144. The statement uses the general `SpringerDatum` and
its `CentralizerFamily` to isolate the equivariance needed in counting.

Let $K$ be algebraically closed, $E=K((t))$, and identify the disc
$\operatorname{Spec}K[[t]]$ with $\operatorname{Spec}R$ compatibly with the
maps from $\operatorname{Spec}E$. For a group $G$ over $E$ with smooth
integral model $N$ over $R$, let $B$ denote its pullback to the disc.
There is a bijection
$$
e:G(E)/N(R)\longrightarrow\operatorname{Gr}_B(K)
$$
sending $g$ to the framed class of the loop corresponding to $g$ via
the generic fibre identification. Here the denominator denotes the image
of integral points in the generic group.

Let $S$ be a Springer datum for $B$ with a separated scheme $S.V$ and a
separated target for the invariant. Use a centralizer family with source
a smooth commutative model $M$ of $T$ on the disc. Suppose evaluation at
the reference section induces $f:T\to G$ under the chosen identifications
of the generic fibres. Then $D$, obtained by applying $e^{-1}$ to the
underlying Grassmannian point, embeds the geometric fibre into the cosets.
For every $a\in T(E)$ and every geometric point $z$ of the fibre,
$$
D(\kappa(a)\cdot z)=f(a)\cdot D(z),
$$
where $\kappa$ sends a rational point to its loop and then to its Picard
class. This statement concerns the geometric action. Compatibility with
Frobenius requires additional descent data.
