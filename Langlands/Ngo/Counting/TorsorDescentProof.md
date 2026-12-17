# Geometric sections and continuous twists of quotient objects

`Langlands.Ngo.Counting.torsorDescent` proves `TorsorDescentStatement`.
Let $G$ be a commutative group scheme locally of finite type over a finite
field $k$, acting on a $k$-scheme $X$. Assume the discrete Galois module of
geometric group points is smooth. Write a quotient object as a left fppf
sheaf torsor $P$ with an equivariant map $a:P\to X$.

## A finite field of definition

The sieve of test schemes admitting sections of $P$ covers $\operatorname{Spec} k$.
In `coverPoint`, `Scheme.exists_flat_mem_of_mem_fppfTopology_over` gives a
nonempty member $Z$ locally of finite presentation over $k$, with a section
$y\in P(Z)$. Since $Z$ is Jacobson, it has a closed point. Its residue field
is finite over $k$ and embeds into $\bar k$. This gives a geometric point
$p$ of $Z$, hence a section $p^*y\in P(\bar k)$.

For any $x\in P(\bar k)$, let $d$ be the unique element of $G(\bar k)$
carrying $p^*y$ to $x$. The key step in `finiteSection` is to descend
$(d,p)$ as a single point of $G\times_k Z$. The product is locally of
finite type. For any such scheme, `finitePoint` writes a geometric point
as a point $s$ together with a $k$-embedding $i:\kappa(s)\hookrightarrow\bar k$
using `Scheme.SpecToEquivOfField` and the equation over the base. The residue
field is algebraic over $k$, so $s$ is closed and $\kappa(s)$ is finite over
$k$. Factoring $i$ through its image gives a point over a finite intermediate
field $E\subseteq\bar k$.

Pull back the section $\operatorname{pr}_1\cdot\operatorname{pr}_2^*y$ on
$G\times_k Z$ along this $E$-point. By naturality of the torsor action its
extension to $\bar k$ is $d\cdot p^*y=x$. This argument works directly with
sections of $P$ without a representability hypothesis on $P$ or a finiteness
hypothesis on $X$.

## Cocycle and point equation

Write $z_x(g)$ for `sectionTwist`, the unique element taking $gx$ to $x$.
If $x$ comes from $E$, then $hx=gx$ whenever $g^{-1}h$ fixes $E$ pointwise.
Indeed the two composite coefficient embeddings $E\to\bar k$ agree, so the
two pullbacks of the section agree. The fixing subgroup is open in the Krull
topology. Thus `twist_locallyConstant` gives local constancy of $z_x$.

By `Action.diff_naturality`, $g(z_x(h))$ takes $(gh)x$ to $gx$. The next
translation by $z_x(g)$ takes $gx$ to $x$. Simple transitivity therefore gives
$$
z_x(gh)=z_x(g)\,g(z_x(h)).
$$
In `twist_cocycle`, `exists_cocycles_one_of_crossedHom` applies to this
identity in additive notation and produces a continuous one-cocycle in
`pointModule k G`. Its values determine it uniquely by `cocycleFun_injective`,
since every tuple indexed by `Fin 1` is constant.

Finally, naturality of $a$ identifies $g(a(x))$ with $a(gx)$. Equivariance
then gives $z_x(g)\cdot g(a(x))=a(z_x(g)\cdot gx)=a(x)$. At geometric
Frobenius $\sigma$ this gives the convention $p\sigma(m)=m$ of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1.3, pp. 136–137,
with $m=a(x)$ and $p=z_x(\sigma)$.
