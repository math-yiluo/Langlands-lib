# Closedness of equivariantly extendible maps

For a lattice map $i:X\to Y$ and actions on $Y$ and a commutative group $D$, `extensions` is the image in $D^X$ of the equivariant homomorphisms $Y\to D$ under restriction along $i$. This subgroup is used to pass from approximate to exact extensions in the geometric idèle class group.

Assume $nY\subseteq i(X)$. Choose $r:Y\to X$ such that $i(r(y))=ny$. If $i$ is injective and equivariant, then $r$ is additive and equivariant and $r(i(x))=nx$. Thus precomposition with $r$ exhibits the $n$-th power of every equivariant homomorphism on $X$ as a member of `extensions`.

The closedness argument only needs the relation $i(r(y))=ny$. Let $D$ be a Hausdorff topological group with continuous action maps. Suppose there is a compact subgroup $N$ and a continuous function $s:D\to D$ with $d/s(d^n)\in N$ for all $d$. If $p$ is the restriction of $q$, then $p(r(y))=q(y)^n$. Consequently $q$ can be written
$$
 q(y)=b(y)s(p(r(y))),\qquad b\in N^Y.
$$
For arbitrary $(p,b)$ the right side defines a function depending continuously on the pair in the product topology. The conditions that it be an equivariant homomorphism and restrict to $p$ are closed. Projecting this closed set onto $D^X$ gives exactly `extensions`. The projection is closed since $N^Y$ is compact. This proves `isClosed_extensions`.

For the idèle classes $D=C_E$ take $N$ to be the compact kernel of the absolute value. For $n>0$, let $s(c)$ be the class of the positive real idèle with scalar $|c|^{1/(n[E:\mathbb Q])}$. Its absolute value is $|c|^{1/n}$, so the required condition holds. The continuity of the roots and the positive real idèle map gives continuity of $s$. Applying the general argument gives `isClosed_class_extensions`.
