# Adjoint exponentials of positive weight vectors

`Langlands.RealReductive.PositiveAdjointExpStatement L ι` is a filtered linear algebra consequence of the bracket grading. It supplies polynomial expressions for flag coordinates and a determinant identity for changes of positive roots.

Let $b$ be a basis of a complex Lie algebra, with finite index set $ι$ of cardinality $N$ and real weights grading the bracket. Suppose $X$ is supported on strictly positive weights. Write $D=\operatorname{ad} X$ and $T=\exp D$. Then $D^N=0$ and

$$T=\sum_{n=0}^{N}\frac{D^n}{n!}.$$

Every complex subspace stable by $D$ is stable by $T$. For $y$ supported in weights at least $c$, the difference $Ty-y$ is supported in weights strictly above $c$. In particular $T$ is upper and has identity associated graded. For every coordinate projection $P$ in this basis, $1+(T-1)P$ has determinant one, whether or not its selected subspace is invariant.
