# Pairing matrix units over a subfield

Let $B$ be a symmetric $K$-bilinear form on matrices over $E/K$ satisfying
$B([X,Y],Z)=B(X,[Y,Z])$. The lemma `InvariantMatrixPairing.exists_transfer`
gives a $K$-linear functional $l:E\to K$ for which
$B(X,Y)=l(\operatorname{tr}(XY))$ whenever $X$ has trace zero.

Write $e_{ij}(a)$ for a matrix unit with entry $a$ and $e_{ij}=e_{ij}(1)$.
Commuting diagonal units and the identity
$[e_{kk},e_{kl}(a)]=e_{kl}(a)$ for $k\ne l$ show that $B(e_{ii},-)$
vanishes on off-diagonal units. Thus when $i\ne j$ we have

$$B(e_{ij}(a),Y)=B(e_{ii},[e_{ij}(a),Y])=l_{ij}(aY_{ji}),$$

where $l_{ij}(b)=B(e_{ii},e_{ii}(b)-e_{jj}(b))$. Applying invariance to
$e_{ij}(a),e_{jk},e_{ki}$ makes this functional independent of $j\ne i$.
Symmetry interchanges $i$ and $j$, giving a single functional $l$.

Fix $Y$ and set $g(X)=B(X,Y)-l(\operatorname{tr}(XY))$. It vanishes on
off-diagonal units. Applying invariance to $[e_{ip}(a),e_{pi}]$ also gives
$g(e_{ii}(a))=g(e_{pp}(a))$. Summing over matrix entries now yields
$g(X)=g(e_{pp}(\operatorname{tr} X))$. For a subsingleton index type,
every trace-zero matrix vanishes, so the zero functional works directly.
