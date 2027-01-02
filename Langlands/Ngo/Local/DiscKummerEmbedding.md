# Embeddings for a tame change of disc parameter

`Langlands.Ngo.Local.DiscKummerEmbeddingStatement` fixes field maps
$K\xrightarrow{f}L\xrightarrow{h}M$ over $k$, where $M$ is algebraically
closed. Let $n$ be positive with nonzero image in $M$ and use the substitution
$X=T^n$. Take fraction fields $R$ of $K[[T]]$, $F$ of $L[[X]]$, and $E$ of
$L[[T]]$. The two series rings over $L$ have the same Lean type. Write
$\Omega$ for the separable closure of $M((X))$ and $D$ for the integral
closure of $M[[X]]$ in $\Omega$. All maps use the indicated compatible
$k$-algebra structures.

There are field maps $g:F\to E$ extending substitution, $e:R\to E$ extending
coefficient change by $f$, and $s:E\to\Omega$ whose restriction to $L[[T]]$
factors through a map $t:L[[T]]\to D$. On series in $X$ the map $t$ after
substitution is ordinary coefficient change by $h$ into $M[[X]]\subset D$.
On $K[[X]]$ substitution followed by $e$ agrees with coefficient change by
$f$ followed by $g$. Every $k$-algebra map $D\to M$ restricting to constant
coefficient on $M[[X]]$ sends $t(y)$ to $h(y(0))$.

This auxiliary result for Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.7, pp. 46–47, combines Kummer series coordinates for the tame cover
with the universal property of fraction fields. It enables comparison of a
ramified frame and its reduction with the geometric generic fibre in the fixed
flag dimension calculation. The degree is given. The statement does not
assert that this particular cover splits a prescribed centralizer.
