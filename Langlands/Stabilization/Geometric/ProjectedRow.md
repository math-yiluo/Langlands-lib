# Regrouping a projected family in an elliptic row

`ProjectedRowStatement` concerns the inner sums of James Arthur,
*A stable trace formula I. General expansions*, §2, (2.6)–(2.8),
pp. 29–33. It is a finite regrouping result for the indexed
unramified product of `InvariantLevel`.

Let $Y$ be an enlargement from $V$ to $S$. For each index $b$ in a
finite family, take an orbital class $c_b$ at $V$, a bounded class
$d_b$ at the added places, and a weight $a_b$. Write $e_b$ for the
basis label of $c_b$ and $q_b$ for the enlarged orbital label of their
product. For a function $l$ on the original basis and any multiplier
$R$ on the added classes, assume `Y.C.EllipticInputs` and
\[
  a_{\rm ell}(e\times k)=\sum_{b\, :\, q_b=e\times k} a_b
   \qquad(l(e)\ne 0,\ \text{all }k).
\]
For each such $e$, only finitely many terms contribute to the elliptic
row and
\[
  Y.\mathrm{row}(R,e)=\sum_{b\, :\, e_b=e} a_bR(d_b).
\]
Moreover $e\mapsto l(e)Y.\mathrm{row}(R,e)$ has finite support and its
sum is $\sum_b l(e_b)a_b R(d_b)$.

The family may have repeated labels. For proper Levi terms one takes
$l$ to be the adjoint restriction coordinate and $R$ the weighted
integral of the added unit. For a single full group row one can take
$l$ supported at a single index. The hypothesis on the projected
coefficients, including any measure ratios entering $a_b$, is separate
from this regrouping.
