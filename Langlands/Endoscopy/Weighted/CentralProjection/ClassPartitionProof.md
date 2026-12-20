# Proof of the class partition

To prove `ClassPartitionStatement`, `classPartition` first constructs an
assignment by choice. Each $y_r$ lies in $Y$, so $f(y_r)$ lies in $X$ and
can be written as $a_r^{-1}x_{p(r)}$ with $a_r\in M$. For **any** such
assignment and $p(r)=i$, equivariance and injectivity of $f$ give
$$
 h y_r=y_r\quad\Longleftrightarrow\quad a_r j(h)a_r^{-1}x_i=x_i.
$$

For coverage, `GeneratesModuloCover.factor` gives $G=Mj(H)$. The subgroup
$M\vee j(H)$ contains all the specified generators and equals $G$.
Normality of the image turns this join into a product.

Two representatives $g,g'$ of a point of $G_{x_i}\backslash G$ have the
same inverse translate of $x_i$, and conversely. Write $g=m j(b)$ and
express $m^{-1}x_i$ in the form $f(c^{-1}y_r)$ with $j(c)\in M$. Then
$m^{-1}x_i=j(c)^{-1}a_r^{-1}x_{p(r)}$ forces $p(r)=i$ by uniqueness of
the ambient class. The coset of $g$ therefore lies in the chart at $r$,
represented by $cb$.

For uniqueness, if the representatives $a_rj(b)$ and $a_sj(c)$ give the
same coset, then $j(cb^{-1})f(y_r)=f(y_s)$. The element
$a_sj(cb^{-1})a_r^{-1}$ belongs to $G_{x_i}$, hence to $M$. Thus $cb^{-1}$
belongs to the covering Levi and takes $y_r$ to $y_s$, forcing $r=s$.
